module
public import HB.Large
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Sparse
open Grid

open Converse

theorem one_bit (d b : ℕ) (e : d = 2^b) : penalty d b ≤ 1 := by
  unfold penalty
  rw [e,Nat.cast_pow,Nat.cast_ofNat,rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_natCast]
  conv_rhs => rw [← lg_two]
  refine logb_le_logb_of_le (by norm_num) ?_ ?_
  · have h : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
    exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr h) (by positivity))
  · field_simp
    linarith

variable {N E : Type} [Fintype N] [Nonempty N] [Fintype E] [Nonempty E] (Q : Bool → Bool → E → N)
    (t : ℕ)
def baseline (t : ℕ) (d : Bool → ℝ) := (16*t+1)*(2-d false-d true)

theorem price (size : Fintype.card N = 2^(16*t)) (m : Fintype.card E = 2^(62*t))
    (h : ∀ b, identifies (orient Q b) (orient Q (!b)))
    (norms : ∀ b, rho (relation (orient Q b) (orient Q (!b))) ≤ 8*(2:ℝ)^(14*t))
    (d : Bool → ℝ) : ((baseline t d - 7:ℝ) : EReal) ≤ L (source (obs Q) (ans Q)) d := by
  have table (b : Bool) :
      lg (rho (relation (orient Q b) (orient Q (!b)))) ≤ (14*t+3:ℝ) := by
    have e := log_table (orient Q b) (orient Q (!b))
      (show (0:ℝ) < 128/(8*2^(14*t)) by positivity)
      ((norms b).trans_eq (by field_simp))
    rw [lg,Nat.cast_ofNat,logb_div (by norm_num) (by positivity),logb_mul (by norm_num) (by positivity),
        show logb 2 ((2:ℝ)^(14*t)) = _ from lg_pow _,
        show logb 2 128 = 7 by
          have h := lg_pow 7; unfold lg at h; simp only [Nat.cast_ofNat] at h; norm_num at h; exact h,
        show logb 2 8 = 3 by
          have h := lg_pow 3; unfold lg at h; simp only [Nat.cast_ofNat] at h; norm_num at h; exact h] at e
    push_cast at e
    simp only [lg, Nat.cast_ofNat] at *
    linarith
  let b := 16*t+1
  have s : Fintype.card (Bool × N) = 2^b := by
    rw [Fintype.card_prod,Fintype.card_bool,size,pow_succ,mul_comm]
  have e : Fintype.card (Bool × E) = 2^(62*t+1) := by
    rw [Fintype.card_prod,Fintype.card_bool,m,pow_succ,mul_comm]
  refine le_trans ?_ (lower (obs Q) (ans Q) (14*t+3) b
    (fun p => tagged_table_post Q p _ h table) (Nat.cast_nonneg _) d)
  rw [EReal.coe_le_coe_iff,e,Nat.cast_pow,Nat.cast_ofNat,lg_pow,
    show lg (Fintype.card (Bool × N)) = b by rw [s,Nat.cast_pow,Nat.cast_ofNat,lg_pow],
    Fintype.sum_bool]
  have r := one_bit _ b s
  unfold baseline b at *
  push_cast at *
  linarith

end HB.Sparse
