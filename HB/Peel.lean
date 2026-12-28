module
public import HB.History

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace HB.Sequence
variable {Ω X I J K U : Type} {Y A : I → Type}
  [Fintype Ω] [Fintype X] [Fintype K] [Fintype U] [Nonempty U]
  [Fintype I] [Fintype J] [LinearOrder J] [∀ i, Fintype (Y i)]
  (s : Problem I Ω X Y A) (l : Layers I X Y A K J U)

def net (j : J) := charge s l j - cond (jointLaw s l.kernel) (l.u j ∘ Prod.snd)
  (fun z => (l.readAt (past univ j) z,s.x z.1))

def join (a b : ℕ) : Fin (2^a) × Fin (2^b) ≃ Fin (2^(a+b)) :=
  Fintype.equivOfCardEq (by simp [pow_add])

variable {S : Finset J} (j : J) {n b : ℕ}

def prepend (p : Plan (X := X) l (insert j S) n)
    (e : Word ((S → U) × X) n → Word U n) (send : Word U n → Fin (2^b))
    (read : ∀ i : Target l j, Word ((seen l S i.val → U) × Y i.val) n →
      Fin (2^b) → Word U n) : Plan (X := X) l S n where
  bits := b+p.bits
  enc x z :=
    let v := e (fun t => (z t,x t))
    join b p.bits (send v,p.enc x (append j z v))
  dec i m y z :=
    let v := (join b p.bits).symm m
    p.dec i v.2 y (after l j i z (fun h => read ⟨i,h⟩ (fun t => (z t,y t)) v.1))

omit [Fintype X] [Fintype J] [Fintype U] [Nonempty U] [∀ i, Fintype (Y i)] in
theorem prepend_good (p : Plan (X := X) l (insert j S) n)
    (e : Word ((S → U) × X) n → Word U n) (send : Word U n → Fin (2^b))
    (read : ∀ i : Target l j, Word ((seen l S i.val → U) × Y i.val) n →
      Fin (2^b) → Word U n) (D : I → ℝ) (w : Word Ω n) (z : Word (S → U) n) :
    let v := e (fun t => (z t,s.x (w t)))
    good s l p D w (append j z v) →
    (∀ i : Target l j, read i (fun t => before s l S i.val (z t,w t)) (send v) = v) →
    good s l (prepend l j p e send read) D w z := by
  intro v hp h i
  let y := s.y i ∘ w
  let Z := fun t (r : seen l S i) => z t ⟨r.1,(mem_inter.mp r.2).1⟩
  have he : after l j i Z (fun a => read ⟨i,a⟩ (fun t => (Z t,y t)) (send v)) =
      (fun t (r : seen l (insert j S) i) => append j z v t ⟨r.1,(mem_inter.mp r.2).1⟩) := by
    funext t r
    unfold after append
    split
    · rename_i hr
      exact congrFun (h ⟨i,hr ▸ (mem_inter.mp r.2).2⟩) t
    · rfl
  change ∑ t, s.loss i (s.x (w t)) ((prepend l j p e send read).dec i
    (join b p.bits (send v,p.enc (s.x ∘ w) (append j z v))) y Z t) ≤ _
  simp only [prepend,Equiv.symm_apply_apply,he]
  exact hp i

omit [Nonempty U] [Fintype X] in
theorem before_charge (hS : S = past univ j) (i : Target l j) :
    cond (jointLaw s l.kernel) (l.u j ∘ Prod.snd)
      (before s l S i.val ∘ (fun z => (view l.u S z.2,z.1))) ≤ charge s l j := by
  refine le_trans ?_ (l.le_charge s j i.val i.property)
  apply refine_cond
  intro z w h
  have hy := congrArg Prod.snd h
  refine Prod.ext ?_ hy
  apply (view_eq _ _ _ _).mpr
  intro r hr
  have ht : r ∈ seen l S i.val := by
    rw [hS]; simp [seen,past] at hr ⊢; tauto
  exact congrFun (congrArg Prod.fst h) ⟨r,ht⟩

theorem peel (hS : S = past univ j) (D : I → ℝ) (R : ℝ)
    (tail : ready s l D (insert j S) R) :
    ready s l D S (net s l j + R) := by
  intro ε δ he hd
  let v := fun z : Ω × K => (view l.u S z.2,z.1)
  let x := fun z : (S → U) × Ω => (z.1,s.x z.2)
  let y := fun i : Target l j => before s l S i.val
  let q := jointLaw s l.kernel
  let u := l.u j ∘ (@Prod.snd Ω K)
  have hc : cond q u (x ∘ v) ≤ charge s l j := by
    unfold v x
    rw [hS]; exact layer_nonnegative s l j
  have ht := Hash.one_step q v x u y (history_channel s.law s.x l.kernel (view l.u S) (l.u j))
    (charge s l j) hc (before_charge s l j hS) (ε/2) (δ/2) (by positivity) (by positivity)
  filter_upwards [ht,tail (ε/2) (δ/4) (by positivity) (by positivity)] with n hn hp
  obtain ⟨p,rate,hp⟩ := hp
  let G := fun (w : Word ((S → U) × Ω) n) (a : Word U n) =>
    good s l p D (Prod.snd ∘ w) (append j (Prod.fst ∘ w) a)
  obtain ⟨b,e,send,read,hr,hb⟩ := hn G
  refine ⟨prepend l j p e send read,?_,?_⟩
  · change (↑(b+p.bits : ℕ) : ℝ) / n ≤ _
    have eq : net s l j = charge s l j - cond q u (x ∘ v) := by
      unfold v x; rw [hS]; rfl
    rw [eq,Nat.cast_add,add_div]
    linarith only [hr,rate]
  · have eq : (q.iid n).mean (fun w => Typical.miss (G (v ∘ w) (u ∘ w))) =
        failure s l p D := by
      apply Law.mean_congr
      intro w _
      change Typical.miss (good s l p D (Prod.fst ∘ w)
        (append j (view l.u S ∘ (Prod.snd ∘ w)) (l.u j ∘ (Prod.snd ∘ w)))) = _
      rw [append_view]
    rw [eq] at hb
    refine le_trans ?_ (hb.trans (by linarith only [hp]))
    apply Law.mean_mono
    intro w
    dsimp only
    unfold Typical.miss
    split_ifs <;> try norm_num
    rename_i no yes
    exact (no (prepend_good s l j p e send read D _ _ yes.1 yes.2)).elim

end HB.Sequence
