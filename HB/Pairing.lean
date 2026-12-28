module
public import HB.Match

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB

def maxList (m n : ℕ) := (range (n/2+1)).sup (listSize m)
def bits (m n : ℕ) := ⌈lg (maxList m n)⌉₊

theorem capacity (m n l : ℕ) (h : 2*l ≤ n) :
    listSize m l ≤ 2 ^ bits m n := by
  have le : listSize m l ≤ maxList m n := le_sup (f := listSize m) (mem_range.mpr (by omega))
  apply le.trans
  by_cases hp : 0 < maxList m n
  · have r := (logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast hp : (0 : ℝ) < maxList m n)).mp (Nat.le_ceil _)
    rw [rpow_natCast] at r
    unfold bits lg
    exact_mod_cast r
  · exact (le_of_not_gt hp).trans (Nat.zero_le _)

variable {n : ℕ} {E : Type} [Fintype E]

def sgn (b : Bool) : ℝ := if b then -1 else 1

structure Layout (t : Word Bool n) where
  l : ℕ
  place : (Bool × Fin l) ↪ Fin n
  tag : ∀ b i, t (place (b,i)) = b
  count : (n : ℝ) - 2 * l = |∑ i, sgn (t i)|

theorem layout_exists (t : Word Bool n) : Nonempty (Layout t) := by
  let c := fun b => Fintype.card {i // t i = b}
  let l := min (c false) (c true)
  have le (b) : Fintype.card (Fin l) ≤ Fintype.card {i // t i = b} := by
    rw [Fintype.card_fin]; cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  let e := fun b => Classical.choice (Function.Embedding.nonempty_of_card_le (le b))
  let f := fun i : Bool × Fin l => (e i.1 i.2).val
  have tag (b i) : t (f (b,i)) = b := (e b i).property
  have inj : Function.Injective f := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have eq := congrArg t h
    rw [tag,tag] at eq
    subst b
    exact Prod.ext rfl ((e a).injective (Subtype.ext h))
  refine ⟨l,⟨f,inj⟩,tag,?_⟩
  have eq (b) : (c b : ℝ) = ∑ i, if t i = b then 1 else 0 := by
    unfold c
    rw [sum_boole,Fintype.card_subtype]
  have add : (n : ℝ) = c false + (c true : ℝ) := by
    rw [eq,eq,← sum_add_distrib]
    have e' (i) : (if t i = false then (1 : ℝ) else 0) +
        (if t i = true then 1 else 0) = 1 := by cases t i <;> norm_num
    simp [e']
  have sub : ∑ i, sgn (t i) = (c false : ℝ) - c true := by
    rw [eq,eq,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    cases t i <;> norm_num [sgn]
  rw [sub,add]
  unfold l
  rw [Nat.cast_min]
  rcases le_total (c false : ℝ) (c true : ℝ) with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

namespace Layout
variable {t : Word Bool n} (a : Layout t)

theorem len : 2*a.l ≤ n := by
  simpa using Fintype.card_le_of_injective _ a.place.injective

def mate (σ : Shuffle a.l) : Fin n → Fin n :=
  Function.extend a.place (fun x => if x.1 then a.place (false,σ.symm x.2)
    else a.place (true,σ x.2)) id

def mismatch (z : Word E n) (σ : Shuffle a.l) :=
  ∑ i, err (z (a.place (false,i))) (z (a.place (true,σ i)))

def discrepancy (z : Word E n) := ∑ b, |∑ i,
  (hit (z (a.place (false,i))) b - hit (z (a.place (true,i))) b)|

omit [Fintype E] in
theorem copy_bound {A : Type} (q : Bool → E → A) (z : Word E n) (σ : Shuffle a.l) :
    (∑ i, err (q (!(t i)) (z i)) (q (t (a.mate σ i)) (z (a.mate σ i)))) ≤
      |∑ i, sgn (t i)| + 2 * a.mismatch z σ := by
  let loss := fun i => err (q (!(t i)) (z i)) (q (t (a.mate σ i)) (z (a.mate σ i)))
  have e (b i) : a.mate σ (a.place (b,i)) =
      if b then a.place (false,σ.symm i) else a.place (true,σ i) :=
    a.place.injective.extend_apply _ _ _
  have le (b : Bool) : ∑ i, loss (a.place (b,i)) ≤ a.mismatch z σ := by
    have er (b : Bool) (u v : E) : err (q b u) (q b v) ≤ err u v := by
      by_cases h : u = v
      · simp [err,h]
      · simp only [err,h,↓reduceIte]; split <;> norm_num
    cases b
    · apply sum_le_sum
      intro i _
      simp only [loss,e,a.tag,Bool.false_eq_true,↓reduceIte,Bool.not_false]
      exact er _ _ _
    · rw [← Equiv.sum_comp σ]
      apply sum_le_sum
      intro i _
      simp only [loss,e,a.tag,↓reduceIte,Bool.not_true,Equiv.symm_apply_apply]
      apply (er _ _ _).trans
      simp [err,eq_comm]
  have gain : (∑ x : Bool × Fin a.l, (1 - loss (a.place x))) ≤ ∑ i, (1 - loss i) := by
    rw [← sum_image (f := fun i => 1 - loss i) a.place.injective.injOn]
    apply sum_le_univ_sum_of_nonneg
    intro i
    unfold loss err
    split <;> norm_num
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at gain
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at gain
  change ∑ i, loss i ≤ _
  rw [← a.count]
  linarith [le true,le false]

theorem book [Nonempty E] :
    ∃ (enc : Word E n → Fin (2 ^ bits (Fintype.card E) n))
      (dec : Fin (2 ^ bits (Fintype.card E) n) → Shuffle a.l),
      ∀ z, 2 * a.mismatch z (dec (enc z)) ≤ a.discrepancy z := by
  obtain ⟨b,hb⟩ := covering (E := E) a.l
  have h (z : Word E n) : ∃ r, 2 * a.mismatch z (b r) ≤ a.discrepancy z :=
    cover_approx (fun i => z (a.place (false,i))) (fun i => z (a.place (true,i))) b hb
  let f := Fin.castLE (capacity (Fintype.card E) n a.l a.len)
  have hf : Function.Injective f := by intro i j eq; exact Fin.ext (congrArg (fun k : Fin (2 ^ bits (Fintype.card E) n) => k.val) eq)
  refine ⟨fun z => f (h z).choose,Function.extend f b (fun _ => 1),fun z => ?_⟩
  rw [hf.extend_apply]
  exact (h z).choose_spec

end Layout
end HB
