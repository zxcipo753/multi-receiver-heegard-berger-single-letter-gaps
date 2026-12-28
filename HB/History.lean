module
public import HB.Transmit
public import HB.Boundary

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace HB
variable {Ω X V U K : Type} [Fintype Ω] [Fintype X] [Fintype U] [Nonempty U]
  [Fintype V] [Fintype K]

theorem Law.unique_mean (p : Law Ω) (x : Ω → X) (u : Ω → U) (k : X → Law U)
    (h : ∀ f : X → U → ℝ, p.mean (fun o => f (x o) (u o)) =
      p.mean (fun o => (k (x o)).mean (f (x o)))) (o : Ω) (ho : 0 < p.p o) (f : U → ℝ) :
    (k (x o)).mean f = (p.given u x (x o)).mean f := by
  let g := fun y z => if y = x o then f z else 0
  have eq := (h g).symm.trans (p.tower u x g).symm
  have test (l : X → Law U) : p.mean (fun i => (l (x i)).mean (g (x i))) =
      p.mass x (x o) * (l (x o)).mean f := by
    unfold Law.mass
    rw [Law.mean,sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases e : x i = x o <;> simp [g,e]
  rw [test,test] at eq
  exact mul_left_cancel₀ (p.mass_pos x o ho).ne' eq

theorem history_channel (p : Law Ω) (x : Ω → X) (k : X → Law K) (v : K → V) (u : K → U)
    (f : V × Ω → U → ℝ) :
    let q := p.extend (k ∘ x)
    let a := fun z : Ω × K => (v z.2,z.1)
    let b := fun t : V × Ω => (t.1,x t.2)
    q.mean (fun z => f (a z) (u z.2)) =
      q.mean (fun z => (q.given (u ∘ Prod.snd) (b ∘ a) (b (a z))).mean (f (a z))) := by
  intro q a b
  let r := fun t : V × X => (k t.2).given u v t.1
  have aux (g : V × Ω → U → ℝ) :
      q.mean (fun z => g (a z) (u z.2)) = q.mean (fun z => (r (b (a z))).mean (g (a z))) := by
    unfold q
    rw [extend_mean,extend_mean]
    exact p.mean_congr fun o _ => ((k (x o)).tower u v (fun t => g (t,o))).symm
  refine (aux f).trans ?_
  exact q.mean_congr fun z hz => q.unique_mean (b ∘ a) (u ∘ Prod.snd) r
    (fun g => aux (g ∘ b)) z hz (f (a z))

namespace Sequence
variable {I J : Type} {Y A : I → Type} [Fintype I] [Fintype J] [LinearOrder J]
  (s : Problem I Ω X Y A) (l : Layers I X Y A K J U)

def seen (S : Finset J) (i : I) := S ∩ l.recv i

structure Plan (S : Finset J) (n : ℕ) where
  bits : ℕ
  enc : Word X n → Word (S → U) n → Fin (2^bits)
  dec : ∀ i, Fin (2^bits) → Word (Y i) n → Word (seen l S i → U) n → Word (A i) n

def good {S : Finset J} {n : ℕ} (p : Plan (X := X) l S n) (D : I → ℝ)
    (w : Word Ω n) (z : Word (S → U) n) :=
  ∀ i, (∑ t, s.loss i (s.x (w t)) (p.dec i (p.enc (s.x ∘ w) z) (s.y i ∘ w)
    (fun r b => z r ⟨b.1,(mem_inter.mp b.2).1⟩) t)) ≤ n * D i

def failure {S : Finset J} {n : ℕ} (p : Plan (X := X) l S n) (D : I → ℝ) :=
  ((jointLaw s l.kernel).iid n).mean (fun w =>
    Typical.miss (good s l p D (Prod.fst ∘ w) (view l.u S ∘ Prod.snd ∘ w)))

def ready (D : I → ℝ) (S : Finset J) (R : ℝ) :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ p : Plan (X := X) l S n,
    (p.bits:ℝ) / n ≤ R + ε ∧ failure s l p D ≤ δ

def append {S : Finset J} (j : J) {n : ℕ} (z : Word (S → U) n) (v : Word U n) :
    Word (↥(insert j S : Finset J) → U) n := fun t r =>
  if h : r.1 = j then v t else z t ⟨r.1,(mem_insert.mp r.2).resolve_left h⟩

omit [Fintype K] [Fintype J] [Fintype U] [Nonempty U] in
theorem append_view {S : Finset J} (j : J) {n : ℕ} (w : Word K n) (u : J → K → U) :
    append j (S := S) (view u S ∘ w) (u j ∘ w) = view u (insert j S) ∘ w := by
  funext t r
  simp only [append,Function.comp_apply,view]
  split
  · rename_i h; rw [h]
  · rfl

abbrev Target (j : J) := {i // j ∈ l.recv i}

def before (S : Finset J) (i : I) (z : (S → U) × Ω) :=
  (fun r : seen l S i => z.1 ⟨r.1,(mem_inter.mp r.2).1⟩,s.y i z.2)

def after {S : Finset J} (j : J) {n : ℕ} (i : I) (z : Word (seen l S i → U) n)
    (v : j ∈ l.recv i → Word U n) : Word (seen l (insert j S) i → U) n := fun t r =>
  if h : r.1 = j then v (h ▸ (mem_inter.mp r.2).2) t else
    z t ⟨r.1,mem_inter.mpr ⟨(mem_insert.mp (mem_inter.mp r.2).1).resolve_left h,(mem_inter.mp r.2).2⟩⟩

end Sequence
end HB
