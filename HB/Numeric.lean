module
public import HB.Noise
public import HB.Orientation
public import HB.Merge

@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Classical Topology
namespace HB
theorem lg_two : lg 2 = 1 := div_self (log_pos (by norm_num : (1 : ℝ) < 2)).ne'

theorem lg_pow (n : ℕ) : lg ((2 : ℝ)^n) = n := by
  rw [lg, Nat.cast_ofNat, logb_pow,show logb 2 2 = 1 from lg_two,mul_one]

theorem penalty_limit (d : ℕ) : Tendsto (fun n : ℕ => penalty d n) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  have a := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := (d : ℝ)-1)).mul h)
  rw [mul_zero,add_zero] at a
  have e := (continuousAt_logb (b := 2) (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp a
  simpa only [penalty,lg,Nat.cast_ofNat,rpow_neg (by norm_num : (0 : ℝ) ≤ 2),rpow_natCast,inv_pow,
    Function.comp_def,logb_one] using e

private theorem list_formula (l : ℕ) : listSize (2^30) l = 2^(30*l) * (60*l+1) := by
  unfold listSize
  rw [Nat.cast_pow,Nat.cast_ofNat,lg_pow,← pow_mul]
  have h : (2 : ℝ)*l*(↑(30 : ℕ))+1 = ↑(60*l+1 : ℕ) := by push_cast; ring
  rw [h,show (2 : ℝ)^(30*l) = ↑(2^(30*l) : ℕ) by rw [Nat.cast_pow,Nat.cast_ofNat],← Nat.cast_mul,Nat.ceil_natCast]

private theorem cap_large (m n b : ℕ) (h : ∀ l, 2*l ≤ n → listSize m l ≤ 2^b) :
    bits m n ≤ b := by
  apply Nat.ceil_le.mpr
  by_cases hp : 0 < maxList m n
  · rw [lg, Nat.cast_ofNat, logb_le_iff_le_rpow (by norm_num) (by positivity),rpow_natCast]
    suffices maxList m n ≤ 2^b by exact_mod_cast this
    apply Finset.sup_le
    intro i hi
    have := mem_range.mp hi
    exact h i (by omega)
  · rw [Nat.eq_zero_of_not_pos hp]
    simp [lg]

def lengthN : ℕ := 2^64

private theorem rate_aux (n t : ℕ) (hn : n ≤ 2*t) (ht : 60*t+1 ≤ 2^70) :
    bits (2^30) n ≤ 30*t+70 := by
  apply cap_large
  intro l hl
  rw [list_formula,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by omega)

theorem concrete_rate : (bits (2^30) lengthN : ℝ) / lengthN ≤ 15 + 1/2^10 := by
  have h : bits (2^30) lengthN ≤ 30 * 2^63 + 70 := by
    exact rate_aux _ _ (by norm_num [lengthN]) (by norm_num)
  have e : (bits (2^30) lengthN : ℝ) ≤ 30 * 2^63 + 70 := by exact_mod_cast h
  exact (div_le_div_of_nonneg_right e (by positivity)).trans (by norm_num [lengthN])

theorem concrete_error : errorBound (2^30) lengthN + lengthN * eta < 1/2^16 := by
  have a : √((((2^30 : ℕ) : ℝ) - 1) / (lengthN : ℝ)) ≤ 1 / 2^17 :=
    sqrt_le_iff.mpr ⟨by norm_num,by norm_num [lengthN]⟩
  have b : (2 : ℝ)^32 ≤ √(lengthN : ℝ) := le_sqrt_of_sq_le (by norm_num [lengthN])
  have c := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2^32) b
  unfold errorBound eta
  apply lt_of_le_of_lt (add_le_add (add_le_add a c) le_rfl)
  norm_num [lengthN]

theorem small_penalty (d : ℕ) (hd : d ≤ 512) (hp : 0 < d) :
    2 * penalty d 32 < 1 / 2^20 := by
  have lp : 0 < log 2 := log_pos (by norm_num)
  have lb : 1 / 2 ≤ log 2 := by
    have t := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [log_inv] at t
    linarith
  have a : (1 : ℝ) ≤ d := by exact_mod_cast hp
  have b : (d : ℝ) ≤ 512 := by exact_mod_cast hd
  unfold penalty lg logb
  rw [Nat.cast_ofNat, rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show (32 : ℝ) = ↑(32 : ℕ) by norm_num,
    rpow_natCast,← mul_div_assoc,div_lt_iff₀ lp]
  have t := log_le_sub_one_of_pos (show 0 < 1 + ((d : ℝ)-1) * ((2 : ℝ)^32)⁻¹ from
    add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr a) (by positivity)))
  linarith

theorem ratio_tag : 6 / 23 < lg (6/5) := by
  have h := logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2^6)
    (show (2 : ℝ)^6 < (6/5)^23 by norm_num)
  rw [show logb 2 ((2 : ℝ)^6) = _ from lg_pow 6,logb_pow] at h
  push_cast at h
  simp only [lg, Nat.cast_ofNat]
  linarith

theorem ratio_binary : 1 / 40 < lg (40/39) := by
  have h := logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) < (40/39)^40 by norm_num)
  rw [show logb 2 2 = 1 from lg_two,logb_pow] at h
  push_cast at h
  simp only [lg, Nat.cast_ofNat]
  linarith

namespace Converse
variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]
  (y a : Bool → X → Y)

theorem zero_lower (v : ℝ) (hv : ∀ q, Post y a q ≤ v) :
    ((lg (Fintype.card X) - lg (Fintype.card Y) - v : ℝ) : EReal) ≤ L (source y a) 0 := by
  let b := lg (Fintype.card X) - lg (Fintype.card Y) - v
  have h := (tendsto_const_nhds (x := b)).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul (penalty_limit (Fintype.card Y)))
  rw [mul_zero,sub_zero] at h
  refine le_of_tendsto (EReal.tendsto_coe.mpr h) (Eventually.of_forall fun n => ?_)
  simpa only [Pi.zero_apply,sum_const_zero,mul_zero,sub_zero,b] using
    lower y a v n hv (by positivity) 0

end Converse
end HB
