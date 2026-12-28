module
public import HB.Boundary
public import Mathlib.Order.Sigma
public import Mathlib.Data.EReal.BigOperators

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB.Law

variable {G : Type} [Fintype G] [DecidableEq G] {K U : G → Type}
  [∀ g, Fintype (K g)] (p : ∀ g, Law (K g))

def product : Law (∀ g, K g) where
  p z := ∏ g, (p g).p (z g)
  nonneg _ := prod_nonneg fun i _ => (p i).nonneg _
  total := by
    rw [← Fintype.prod_sum (κ := K) (fun i x => (p i).p x)]
    simp [Law.total]

theorem product_mean (g : G) (f : K g → ℝ) :
    (product p).mean (fun z => f (z g)) = (p g).mean f := by
  let F : ∀ i, K i → ℝ := fun i z => if h : i = g then f (h ▸ z) else 1
  let w := fun i z => (p i).p z * F i z
  calc
    _ = ∑ z : ∀ i, K i, ∏ i, w i (z i) := by
      apply sum_congr rfl
      intro z _
      have e : ∏ i, F i (z i) = f (z g) := by
        rw [prod_eq_single g]
        · simp [F]
        · intro j _ h; simp [F,h]
        · simp
      simp only [w,prod_mul_distrib,e,product]
    _ = ∏ i, ∑ z, w i z := (Fintype.prod_sum w).symm
    _ = _ := by
      rw [prod_eq_single g]
      · simp [w,F,Law.mean]
      · intro j _ h; simp [w,F,h,Law.total]
      · simp

theorem product_H (u : ∀ i, K i → U i) :
    H (product p) (fun z i => u i (z i)) = ∑ i, H (p i) (u i) := by
  let v := fun (z : ∀ i, K i) i => u i (z i)
  have he (z) : (product p).mass v (v z) = ∏ i, (p i).mass (u i) (u i (z i)) := by
    unfold mass
    rw [Fintype.prod_sum (κ := K) (fun i x => if u i x = u i (z i) then (p i).p x else 0)]
    apply sum_congr rfl
    intro w _
    simp only [v,product,Fintype.prod_ite_zero,funext_iff]
  calc
    _ = (product p).mean (fun z => ∑ i, -lg ((p i).mass (u i) (u i (z i)))) := by
      apply Law.mean_congr
      intro z hz
      have e := ((product p).mass_pos v z hz).ne'
      rw [he] at e
      change -lg ((product p).mass v (v z)) = _
      simp only [he,lg,Real.logb_prod _ _ (prod_ne_zero_iff.mp e),sum_neg_distrib]
    _ = _ := by
      rw [mean_sum]
      exact sum_congr rfl fun i _ => product_mean p i (fun a => -lg ((p i).mass (u i) (u i a)))

end HB.Law
