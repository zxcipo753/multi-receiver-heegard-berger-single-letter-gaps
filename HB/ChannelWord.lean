module
public import HB.Compression

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical
namespace HB
variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [Fintype Y]
  (p : Law Ω) (x : Ω → X) (y : Ω → Y) (ch : X → Law Y)
  (h : ∀ f : X → Y → ℝ, p.mean (fun o => f (x o) (y o)) =
    p.mean (fun o => (ch (x o)).mean (f (x o))))

theorem Law.mass_test {V : Type} (f : Ω → V) (u : V) :
    p.mass f u = p.mean (fun o => if f o = u then 1 else 0) := by
  simp [Law.mean,Law.mass]

include h in
theorem channel_word {b : ℕ} (f : Word X b → Word Y b → ℝ) :
    (p.iid b).mean (fun w => f (x ∘ w) (y ∘ w)) =
    (p.iid b).mean (fun w => (Law.vector (ch ∘ x ∘ w)).mean (f (x ∘ w))) := by
  let q := p.extend (ch ∘ x)
  let g := fun o => (x o,y o)
  let k := fun u : Ω × Y => (x u.1,u.2)
  let F := fun u : Word (X × Y) b => f (Prod.fst ∘ u) (Prod.snd ∘ u)
  have he : p.push g = q.push k := by
    have h₀ : (p.push g).p = (q.push k).p := by
      funext u
      have t (φ : X × Y → ℝ) : p.mean (fun o => φ (g o)) = q.mean (fun z => φ (k z)) := by
        unfold q
        rw [extend_mean]
        exact h (fun a v => φ (a,v))
      change p.mass g u = q.mass k u
      rw [Law.mass_test,Law.mass_test]
      exact t (fun a => @ite ℝ (a = u) (Classical.propDecidable _) 1 0)
    generalize p.push g = a at *
    generalize q.push k = v at *
    cases a; cases v; congr
  have h₁ := p.iid_expect g F
  rw [he,← Law.iid_expect] at h₁
  refine h₁.trans ?_
  let e := Equiv.arrowProdEquivProdArrow (Fin b) (fun _ => Ω) (fun _ => Y)
  simp only [Law.mean,mul_sum]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro z _
  simp only [Law.iid,q,Law.extend,prod_mul_distrib,Law.vector,mul_assoc]
  rfl

omit [Fintype X] in
include h in
theorem channel_sum {n : ℕ} (f : Fin n → Word X n → Y → ℝ) :
    (p.iid n).mean (fun w => ∑ i, f i (x ∘ w) (y (w i))) =
      (p.iid n).mean (fun w => ∑ i, (ch (x (w i))).mean (f i (x ∘ w))) := by
  rw [Law.mean_sum,Law.mean_sum]
  apply sum_congr rfl
  intro i _
  rw [← iid_update p i,← iid_update p i (fun w => (ch (x (w i))).mean (f i (x ∘ w)))]
  rw [Law.mean_comm p (p.iid n),Law.mean_comm p (p.iid n)]
  apply Law.mean_congr
  intro w _
  have e (o : Ω) : x ∘ update w i o = update (x ∘ w) i (x o) := by
    funext j; by_cases he : j = i <;> simp [he]
  simp only [update_self,e]
  exact h (fun a => f i (update (x ∘ w) i a))

theorem regroup {n b : ℕ} (f : Word (Word Ω b) n → ℝ) :
    (p.iid (n*b)).mean (fun w => f (block w)) = ((p.iid b).iid n).mean f := by
  let e : Word Ω (n*b) ≃ Word (Word Ω b) n :=
    (finProdFinEquiv.symm.arrowCongr (Equiv.refl Ω)).trans (Equiv.curry _ _ _)
  apply Fintype.sum_equiv e
  intro w
  have eq : e w = block w := rfl
  rw [eq]
  simp only [Law.iid]
  rw [← Equiv.prod_comp (finProdFinEquiv (m := n) (n := b)) (fun i => p.p (w i)),
    Fintype.prod_prod_type]
  rfl

end HB
