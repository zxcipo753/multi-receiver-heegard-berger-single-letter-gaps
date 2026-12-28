module
public import HB.Code

@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Classical Topology
namespace HB

theorem rate_estimate (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (bits m n : ℝ) / n ≤ lg m / 2 + (2 / log 2) / √(n : ℝ) +
      (lg (lg m + 2) + 1) / n := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have ml : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have nl : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have lm : 0 ≤ lg m := logb_nonneg (by norm_num) ml
  obtain ⟨l,hl,e⟩ := exists_mem_eq_sup (range (n/2+1)) ⟨0,by simp⟩ (listSize m)
  have hl' : 2 * (l : ℝ) ≤ n := by
    have h := mem_range.mp hl
    exact_mod_cast (show 2*l ≤ n by omega)
  have h0 : 1 ≤ (maxList m n : ℝ) := by
    have h : listSize m 0 ≤ maxList m n := le_sup (f := listSize m) (mem_range.mpr (by omega))
    apply le_trans _ (Nat.cast_le.mpr h)
    simp [listSize]
  have h1 : (maxList m n : ℝ) ≤ (m : ℝ)^l * n * (lg m + 2) := by
    unfold maxList
    rw [e]
    apply le_trans (Nat.ceil_lt_add_one (show 0 ≤ (m : ℝ)^l * (2*l*lg m + 1) by positivity)).le
    have t := mul_le_mul_of_nonneg_right hl' lm
    have p := one_le_pow₀ ml (n := l)
    nlinarith [mul_le_mul_of_nonneg_left t (pow_nonneg hp.le l),
      mul_le_mul_of_nonneg_left nl (pow_nonneg hp.le l)]
  have logn : lg n ≤ 2 / log 2 * √(n : ℝ) := by
    have h := log_le_sub_one_of_pos (sqrt_pos_of_pos np)
    rw [log_sqrt np.le] at h
    unfold lg logb
    rw [Nat.cast_ofNat, div_mul_eq_mul_div]
    apply (div_le_div_iff_of_pos_right (log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    linarith
  have h2 := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) < maxList m n) h1
  rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) np.ne',logb_pow] at h2
  have h3 : (bits m n : ℝ) ≤ n * lg m / 2 + 2 / log 2 * √(n : ℝ) + lg (lg m + 2) + 1 := by
    apply (Nat.ceil_lt_add_one (logb_nonneg (by norm_num : (1 : ℝ) < 2) h0)).le.trans
    simp only [lg, Nat.cast_ofNat] at *
    linarith [mul_le_mul_of_nonneg_right hl' lm]
  apply (div_le_iff₀ np).mpr
  apply h3.trans_eq
  have sp : 0 < √(n : ℝ) := sqrt_pos_of_pos np
  rw [add_mul,add_mul,div_mul_cancel₀ _ np.ne',show 2 / log 2 / √(n : ℝ) * n =
    2 / log 2 * √(n : ℝ) by
      conv_lhs => rhs; rw [← sq_sqrt np.le]
      field_simp]
  ring

end HB
