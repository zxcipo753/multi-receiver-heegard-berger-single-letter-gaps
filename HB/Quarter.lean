module
public import HB.Matrix
public import HB.Product
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Grid

theorem quarter (s : ℝ) (hs : 0 ≤ s) :
    (exp (3*s/4) + 3 * exp (-s/4))/4 ≤ exp (s^2/8) := by
  let g := fun t : ℝ => 1+t - 4 * exp t / (exp t + 3)
  have dg (t : ℝ) : HasDerivAt g (1 - 12*exp t / (exp t+3)^2) t := by
    have e := Real.hasDerivAt_exp t
    convert ((hasDerivAt_id' t).const_add 1).sub
      ((e.const_mul 4).div (e.add_const 3) (by positivity)) using 1
    field_simp
    ring
  have mg : Monotone g := by
    apply monotone_of_deriv_nonneg (fun t => (dg t).differentiableAt)
    intro t
    rw [(dg t).deriv]
    field_simp
    nlinarith [sq_nonneg (exp t - 3)]
  let f := fun t : ℝ => exp (-t/4-t^2/8) * (exp t+3)
  have df (t : ℝ) : HasDerivAt f (-f t*g t/4) t := by
    have e := hasDerivAt_id' t
    convert (((e.neg.div_const 4).sub ((e.pow 2).div_const 8)).exp.mul
      ((Real.hasDerivAt_exp t).add_const 3)) using 1
    dsimp [f,g]
    field_simp
    ring
  have mf : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t _ => (df t).continuousAt.continuousWithinAt)
      (fun t _ => (df t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(df t).deriv]
    have h : 0 ≤ g t := le_trans (by norm_num [g] : (0:ℝ) ≤ g 0)
      (mg (show 0 ≤ t from interior_subset ht))
    have p : 0 < f t := by unfold f; positivity
    rw [neg_mul,neg_div]
    exact neg_nonpos.mpr (by positivity)
  have h := mf (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) (show s ∈ Set.Ici 0 from hs) hs
  norm_num [f,exp_sub,exp_add,neg_div,exp_neg] at h
  rw [show 3*s/4 = s + -(s/4) by ring,exp_add,exp_neg,neg_div,exp_neg]
  field_simp at h ⊢
  linarith


abbrev Color := Fin 4
def paint : Law Color := ⟨fun _ => 1/4,by norm_num,by norm_num⟩
def hit (c d : Color) : ℝ := if d = c then 1 else 0

theorem color_mean (c : Color) (s : ℝ) (hs : 0 ≤ s) :
    paint.mean (fun d => exp (s * (hit c d - 1/4))) ≤ exp (s^2/8) := by
  refine le_trans ?_ (quarter s hs)
  have h (d : Color) : exp (s*(hit c d - 1/4)) =
      (if d = c then exp (3*s/4) - exp (-s/4) else 0) + exp (-s/4) := by
    by_cases e : d = c <;> simp only [hit,e,↓reduceIte,sub_add_cancel,zero_add] <;> apply congrArg exp <;> ring
  simp only [Law.mean,paint,h,← mul_sum,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
  norm_num [Color]
  linarith

variable {J K : Type} [Fintype J] [Fintype K]
def colors (K : Type) [Fintype K] := Law.vector (fun _ : K => paint)

theorem product_bound (c : Color) (s : K → ℝ) (hs : ∀ k, 0 ≤ s k) :
    (colors K).mean (fun d => exp (∑ k, s k * (hit c (d k) - 1/4))) ≤
    exp ((∑ k, (s k)^2) / 8) := by
  simp only [Law.mean,colors,Law.vector,exp_sum,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : K => Color)
    (fun k d => paint.p d * exp (s k * (hit c d - 1/4))),sum_div,exp_sum]
  gcongr with i
  · exact fun i _ => sum_nonneg fun d _ => mul_nonneg (paint.nonneg _) (exp_pos _).le
  · exact color_mean c _ (hs i)

theorem grouped (c : Color) (key : J → K) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : ℕ) (hd : ∀ k, #{i | key i = k} ≤ D) :
    (colors K).mean (fun d => exp (∑ i, w i * (hit c (d (key i)) - 1/4))) ≤
      exp (D * (∑ i, (w i)^2) / 8) := by
  let s := fun k => ∑ i with key i = k, w i
  have h (d : K → Color) : (∑ k, s k * (hit c (d k) - 1/4)) =
      ∑ i, w i * (hit c (d (key i)) - 1/4) := by
    simp only [s,sum_mul]
    rw [← sum_fiberwise univ key (fun i => w i * (hit c (d (key i)) - 1/4))]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  simp_rw [← h]
  refine (product_bound c s (fun _ => sum_nonneg fun i _ => hw i)).trans (exp_le_exp.mpr ?_)
  rw [← sum_fiberwise univ key (fun i => (w i)^2),mul_sum]
  gcongr with k
  have b := sum_mul_sq_le_sq_mul_sq (univ.filter fun i => key i = k) (fun _ => (1:ℝ)) w
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at b
  exact b.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd k) (sum_nonneg fun i _ => sq_nonneg _))

end HB.Grid
