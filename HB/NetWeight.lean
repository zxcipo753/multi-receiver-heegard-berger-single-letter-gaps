module
public import HB.Quarter
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Grid

abbrev Digit := Fin 50
def val (i : Digit) : ℝ := i.val
def weight (l : ℝ) (i : Digit) := exp (-l*(val i - 3)^2)

theorem series (l : ℝ) (hl : 0 < l) (m : ℕ) :
    (∑ i ∈ range m, exp (-l*((i:ℝ)+1)^2)) ≤ 1/(exp l - 1) := by
  have ep : 1 < exp l := one_lt_exp_iff.mpr hl
  induction m with
  | zero => simp; exact hl.le
  | succ m ih =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero,zero_add,one_pow,mul_one, Nat.cast_add,Nat.cast_one]
    have b : (∑ i ∈ range m, exp (-l * ((i:ℝ)+1+1)^2)) ≤
        exp (-l) * (∑ i ∈ range m, exp (-l * ((i:ℝ)+1)^2)) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← exp_add,exp_le_exp]
      nlinarith [mul_nonneg hl.le (Nat.cast_nonneg (α := ℝ) i)]
    refine (add_le_add_left (b.trans (mul_le_mul_of_nonneg_left ih (exp_pos _).le)) _).trans_eq ?_
    rw [exp_neg]
    have : 0 < exp l - 1 := by linarith
    field_simp
    ring

theorem normalizer (l : ℝ) (hl : 0 < l) :
    (∑ i, weight l i) ≤ 1 + 2/(exp l - 1) := by
  let f := fun n : ℕ => exp (-l*((n:ℝ)-3)^2)
  change (∑ i : Fin 50, f i.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range, show 50 = 4+46 by rfl,sum_range_add]
  have h : (∑ i ∈ range 4, f i) = 1 + ∑ i ∈ range 3, exp (-l*((i:ℝ)+1)^2) := by
    norm_num [sum_range_succ,f]
    ring
  rw [h]
  have h' (i : ℕ) : f (4+i) = exp (-l*((i:ℝ)+1)^2) := by
    unfold f
    push_cast
    rw [show 4+(i:ℝ)-3 = i+1 by ring]
  simp_rw [h']
  rw [show 2/(exp l - 1) = 1/(exp l - 1) + 1/(exp l - 1) by ring]
  linarith only [series l hl 3,series l hl 46]

lemma exp16 (x : ℝ) (h : 0 ≤ x) : (x / 16 + 1)^16 ≤ exp x := by
  refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp (x/16)) 16).trans_eq ?_
  rw [← exp_nat_mul]
  norm_num
  ring

theorem net_cost (l B : ℝ) (hl : 0 < l)
    (h : 256*(1+2/((l/16+1)^16-1)) ≤ (2.718:ℝ)^6*((B-6)/16+1)^16)
    (hb : 6 ≤ B) :
    256*(∑ i, weight l i) ≤ exp B := by
  have hx : 0 < (l/16+1)^16-1 := by
    exact sub_pos.mpr (one_lt_pow₀ (by linarith) (by decide))
  have hh := normalizer l hl
  have hy : 2/(exp l - 1) ≤ 2/((l/16+1)^16-1) := by gcongr; exact exp16 l hl.le
  refine le_trans (by linarith only [hh,hy] :
    256*(∑ i, weight l i) ≤ 256*(1+2/((l/16+1)^16-1))) (h.trans ?_)
  have he : (2.718:ℝ)^6 ≤ exp (6:ℝ) := by
    have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (by linarith [exp_one_gt_d9] : (2.718:ℝ) ≤ exp 1) 6
    rw [← exp_nat_mul] at p
    norm_num at p ⊢
    exact p
  refine (mul_le_mul he (exp16 (B-6) (by linarith)) (by positivity) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,add_sub_cancel]

end HB.Grid
