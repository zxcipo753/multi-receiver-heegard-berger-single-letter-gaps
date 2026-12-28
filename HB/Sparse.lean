module
public import HB.Relation
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Sparse
open Grid

theorem bernoulli (q : ℝ) (hq : 1 < q) (s : ℝ) (hs : 0 ≤ s) :
    exp (-s/q-s^2/8) * (exp s + (q-1)) ≤ q := by
  have hp := sub_pos.mpr hq
  have hq' : 0 < q := by linarith
  let g := fun t : ℝ => 1/q+t/4 - 1 * exp t / (exp t + (q-1))
  have dg (t : ℝ) : HasDerivAt g (1/4 - (q-1)*exp t / (exp t+(q-1))^2) t := by
    have e := Real.hasDerivAt_exp t
    convert (((hasDerivAt_id' t).div_const 4).const_add (1/q)).sub
      ((e.const_mul 1).div (e.add_const (q-1)) (by positivity)) using 1
    field_simp
    ring
  have mg : Monotone g := by
    apply monotone_of_deriv_nonneg (fun t => (dg t).differentiableAt)
    intro t
    rw [(dg t).deriv]
    field_simp
    nlinarith [sq_nonneg (exp t - (q-1))]
  let f := fun t : ℝ => exp (-t/q-t^2/8) * (exp t+(q-1))
  have df (t : ℝ) : HasDerivAt f (-f t*g t) t := by
    have e := hasDerivAt_id' t
    convert (((e.neg.div_const q).sub ((e.pow 2).div_const 8)).exp.mul
      ((Real.hasDerivAt_exp t).add_const (q-1))) using 1
    dsimp [f,g]
    field_simp
    ring
  have mf : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t _ => (df t).continuousAt.continuousWithinAt)
      (fun t _ => (df t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(df t).deriv]
    have h : 0 ≤ g t := le_trans (by simp [g,show 1+(q-1)=q by ring] : (0:ℝ) ≤ g 0)
      (mg (show 0 ≤ t from interior_subset ht))
    have p : 0 < f t := by unfold f; positivity
    rw [neg_mul]
    exact neg_nonpos.mpr (by positivity)
  have h := mf (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) (show s ∈ Set.Ici 0 from hs) hs
  exact h.trans_eq (by simp [f])

variable {q : ℕ} [NeZero q]
def trial (q : ℕ) [NeZero q] := uniform (Fin q)
def mark (c d : Fin q) : ℝ := if d = c then 1 else 0

theorem trial_bound (hq : 1 < q) (c : Fin q) (s : ℝ) (hs : 0 ≤ s) :
    (trial q).mean (fun d => exp (s * (mark c d - 1/q))) ≤ exp (s^2/8) := by
  have a (d : Fin q) : exp (s*(mark c d - 1/q)) =
      exp (-s/q) * ((if d = c then exp s - 1 else 0) + 1) := by
    by_cases h : d = c
    · simp only [mark,h,↓reduceIte,sub_add_cancel,← exp_add]; congr 1; ring
    · simp only [mark,h,↓reduceIte,zero_add,mul_one]; congr 1; ring
  simp only [Law.mean,trial,uniform,Fintype.card_fin,a,← mul_sum,sum_add_distrib,
    sum_ite_eq',mem_univ,↓reduceIte,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have b := bernoulli (q:ℝ) (by exact_mod_cast hq) s hs
  rw [exp_sub,div_mul_eq_mul_div,div_le_iff₀ (exp_pos _)] at b
  rw [neg_div] at b
  field_simp
  linarith


variable {J K : Type} [Fintype J] [Fintype K]
def pool (q : ℕ) [NeZero q] (K : Type) [Fintype K] [DecidableEq K] := Law.vector (fun _ : K => trial q)
variable [DecidableEq K]
theorem product_bound (hq : 1 < q) (c : Fin q) (s : K → ℝ) (hs : ∀ k, 0 ≤ s k) :
    (pool q K).mean (fun d => exp (∑ k, s k * (mark c (d k) - 1/q))) ≤
    exp ((∑ k, (s k)^2) / 8) := by
  simp only [Law.mean,pool,Law.vector,exp_sum,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : K => Fin q)
    (fun k d => (trial q).p d * exp (s k * (mark c d - 1/q))),sum_div,exp_sum]
  gcongr with i
  · exact fun i _ => sum_nonneg fun d _ => mul_nonneg ((trial q).nonneg _) (exp_pos _).le
  · exact trial_bound hq c _ (hs i)

theorem grouped (hq : 1 < q) (c : Fin q) (key : J → K) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : ℕ) (hd : ∀ k, #{i | key i = k} ≤ D) :
    (pool q K).mean (fun d => exp (∑ i, w i * (mark c (d (key i)) - 1/q))) ≤
      exp (D * (∑ i, (w i)^2) / 8) := by
  let s := fun k => ∑ i with key i = k, w i
  have h (d : K → Fin q) : (∑ k, s k * (mark c (d k) - 1/q)) =
      ∑ i, w i * (mark c (d (key i)) - 1/q) := by
    simp only [s,sum_mul]
    rw [← sum_fiberwise univ key (fun i => w i * (mark c (d (key i)) - 1/q))]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  simp_rw [← h]
  refine (product_bound hq c s (fun _ => sum_nonneg fun i _ => hw i)).trans (exp_le_exp.mpr ?_)
  rw [← sum_fiberwise univ key (fun i => (w i)^2),mul_sum]
  gcongr with k
  have b := sum_mul_sq_le_sq_mul_sq (univ.filter fun i => key i = k) (fun _ => (1:ℝ)) w
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at b
  exact b.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd k) (sum_nonneg fun i _ => sq_nonneg _))

end HB.Sparse
