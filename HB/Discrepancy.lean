module
public import HB.Variance

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB
variable {E : Type} [Fintype E] [Nonempty E] {n : ℕ}

theorem tag_bound (n : ℕ) :
    ((uniform Bool).iid n).mean (fun t => |∑ i, sgn (t i)|) ≤ √n := by
  have h := Law.variance (uniform Bool) (f := sgn) (by norm_num [Law.mean,uniform,Fintype.sum_bool,sgn])
    (Function.Embedding.refl (Fin n)) (fun _ => 1) (by simp)
  have e : (uniform Bool).mean (fun b => sgn b ^ 2) = 1 := by
    norm_num [Law.mean,uniform,Fintype.sum_bool,sgn]
  rw [e,mul_one,Fintype.card_fin] at h
  simp only [one_mul,Function.Embedding.refl_apply] at h
  exact (Law.mean_absolute _ (fun t : Word Bool n => ∑ i, sgn (t i))).trans_eq (congrArg _ h)

theorem Layout.expected {t : Word Bool n} (a : Layout t) :
    ((uniform E).iid n).mean a.discrepancy ≤ √((n : ℝ) * (Fintype.card E - (1 : ℝ))) := by
  let m := (Fintype.card E : ℝ)
  let p := uniform E
  have mp : 0 < m := by unfold m; positivity
  have ml : 1 ≤ m := by unfold m; exact_mod_cast (Fintype.card_pos (α := E))
  let f := fun b u : E => hit u b - 1/m
  have zero (b : E) : p.mean (f b) = 0 := by
    simp only [p,Law.mean,uniform,f,hit,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,
      Fintype.sum_ite_eq',sum_const,card_univ,nsmul_eq_mul]
    unfold m at *
    field_simp
    ring
  have sq (b : E) : p.mean (fun u => f b u ^ 2) = (m-1)/m^2 := by
    have e (u) : f b u ^ 2 = (if u = b then 1 - 2/m else 0) + (1/m)^2 := by
      unfold f hit; split <;> ring
    simp only [p,Law.mean,uniform,e,mul_add,sum_add_distrib,mul_ite,mul_zero,
      Fintype.sum_ite_eq',sum_const,card_univ,nsmul_eq_mul]
    unfold m at *
    field_simp
    ring
  let d := fun b (z : Word E n) =>
    ∑ i, (hit (z (a.place (false,i))) b - hit (z (a.place (true,i))) b)
  have bd (b) : (p.iid n).mean (fun z => |d b z|) ≤ √((n : ℝ) * (m-1)) / m := by
    have h := p.variance (zero b) a.place (fun i => sgn i.1)
      (by intro i; unfold sgn; split <;> norm_num)
    have e (z : Word E n) :
        ∑ i, sgn i.1 * f b (z (a.place i)) = d b z := by
      rw [Fintype.sum_prod_type,Fintype.sum_bool]
      unfold d
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp [sgn,f]
    simp only [e,sq b,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
    apply (Law.mean_absolute _ (d b)).trans
    rw [h, show √((n : ℝ) * (m-1)) / m = √((n : ℝ) * (m-1) / m^2) by
      rw [sqrt_div (mul_nonneg (by positivity) (sub_nonneg.mpr ml)),sqrt_sq mp.le]]
    apply sqrt_le_sqrt
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast a.len) (sub_nonneg.mpr ml)) (sq_nonneg _)
  change (p.iid n).mean (fun z => ∑ b, |d b z|) ≤ √((n : ℝ) * (m-1))
  rw [Law.mean_sum _ (fun b z => |d b z|)]
  refine (sum_le_sum fun b _ => bd b).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel₀ _ mp.ne'

end HB
