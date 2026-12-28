module
public import HB.Certificate
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Grid

variable {N K : Type} [Fintype N] [Fintype K]
def draw (key : N × N → K) (c : Color) (d : K → Color) (i j : N) := hit c (d (key (i,j)))
def wt (p : Param) (a : N → Digit) := ∏ i, weight (16*p.θ) (a i)

theorem average (p : Param) (key : N × N → K) (c : Color)
    (hd : ∀ k, #{i | key i = k} ≤ p.D) (a b : N → Digit) :
    (colors K).mean (fun d => exp (score p (draw key c d) (val ∘ a) (val ∘ b))) ≤
      wt p a * wt p b := by
  let x := val ∘ a
  let y := val ∘ b
  let w := fun i : N × N => p.θ*x i.1*y i.2
  have t := p.pos
  have h := grouped c key w (by intro i; unfold w x y val; simp only [Function.comp_apply]; positivity) p.D hd
  have e (d : K → Color) : (∑ i, w i * (hit c (d (key i)) - 1/4)) =
      bil (center p (draw key c d)) x y := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [w,center,draw]; ring
  have r : (∑ i, w i ^ 2) = p.θ^2 * energy x * energy y := by
    rw [Fintype.sum_prod_type]
    simp only [w,mul_pow,energy,← mul_sum]
    rw [← sum_mul, ← mul_sum]
  simp_rw [e,r] at h
  have f (u : N → Digit) : wt p u = exp (-(16*p.θ)*fee (val ∘ u)) := by
    simp only [wt,fee,mul_sum,exp_sum,Function.comp_apply,weight]
  rw [f,f,← exp_add]
  simp only [score,exp_sub,Law.mean,← mul_div_assoc,← sum_div]
  unfold Law.mean at h
  change _ / exp (16*p.θ*(fee x+fee y)) ≤ exp (-(16*p.θ)*fee x + -(16*p.θ)*fee y)
  rw [div_le_iff₀ (exp_pos _),← exp_add,div_le_iff₀ (exp_pos _),← exp_add]
  refine h.trans_eq ?_
  congr 1
  ring

abbrev Test (N : Type) := Color × Bool × (N → N) × (N → N)

set_option exponentiation.threshold 600 in
theorem select (p : Param) (size : Fintype.card N = 256)
    (key : Test N → N × N → K) (hd : ∀ z k, #{i | key z i = k} ≤ p.D) :
    ∃ d : K → Color, ∀ z : Test N, ∀ x y : N → ℝ, unitVec x → unitVec y →
      bil (draw (key z) z.1 d) (fun i => |x i|) (fun i => |y i|) ≤ p.T := by
  let term := fun d (z : Test N) (a b : N → Digit) =>
    exp (score p (draw (key z) z.1 d) (val ∘ a) (val ∘ b))
  let total := fun d => ∑ z, ∑ a, ∑ b, term d z a b
  let W := ∑ i, weight (16*p.θ) i
  have w : (∑ a : N → Digit, wt p a) = W^256 := by
    rw [show 256 = Fintype.card N from size.symm]
    symm
    simpa only [prod_const,card_univ,wt,W] using
      (Fintype.prod_sum (κ := fun _ : N => Digit) (fun _ => weight (16*p.θ)))
  have h : (colors K).mean total < exp (512*p.B+4) := by
    unfold total
    simp only [Law.mean_sum]
    refine lt_of_le_of_lt (sum_le_sum fun z _ => sum_le_sum fun a _ =>
      sum_le_sum fun b _ => average p (key z) z.1 (hd z) a b) ?_
    simp only [← mul_sum,← sum_mul,w,sum_const,card_univ,nsmul_eq_mul]
    have cnt : Fintype.card (Test N) = 8*256^256*256^256 := by
      simp only [Test,Color,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
        Fintype.card_fun,size]
      ring
    rw [cnt]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have f : W^256 * (8 * (256:ℝ)^256 * 256^256 * W^256) = (256*W)^512 * 8 := by ring
    rw [f,exp_add,show (512:ℝ) = ↑(512:ℕ) by norm_num,exp_nat_mul]
    have n : 0 ≤ W := sum_nonneg fun i _ => (exp_pos _).le
    have a : (8:ℝ) < exp 4 := by
      have r := pow_lt_pow_left₀ exp_one_gt_two (by norm_num) (show 4 ≠ 0 by decide)
      rw [← exp_nat_mul] at r
      norm_num at r
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ 256*W) p.cost 512) (by norm_num))
        (mul_lt_mul_of_pos_left a (by positivity))
  obtain ⟨d,good⟩ : ∃ d, total d < exp (512*p.B+4) := by
    by_contra! bad
    exact h.not_ge (((colors K).mean_const _).symm.le.trans ((colors K).mean_mono bad))
  refine ⟨d,fun z => spectral p size _ ?_⟩
  intro a b
  apply exp_le_exp.mp
  refine le_trans ?_ good.le
  exact (single_le_sum (f := term d z a) (fun i _ => (exp_pos _).le) (mem_univ b)).trans
    ((single_le_sum (f := fun a => ∑ b, term d z a b)
      (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) (mem_univ a)).trans
      (single_le_sum (f := fun z => ∑ a, ∑ b, term d z a b)
        (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) (mem_univ z)))

end HB.Grid
