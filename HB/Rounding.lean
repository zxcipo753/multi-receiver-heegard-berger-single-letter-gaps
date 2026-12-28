module
public import HB.NetWeight
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Grid

theorem digit_round (x c A B : ℝ) (hx : 0 ≤ x) (h : x ≤ 48) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ∃ i : Digit, c*x - A*(x^2+1/4) - B*((x-3)^2+1/4) ≤
      c * val i - A*(val i)^2 - B*(val i - 3)^2 := by
  let n := ⌊x⌋₊
  have lo : (n:ℝ) ≤ x := Nat.floor_le hx
  have hi : x < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : n ≤ 48 := by exact_mod_cast lo.trans h
  by_cases e : c - 2*A*x - 2*B*(x-3) ≤ (A+B)*(2*(n:ℝ)+1-2*x)
  · refine ⟨⟨n,by omega⟩,?_⟩
    simp only [val]
    linarith only [mul_le_mul_of_nonneg_right e (sub_nonneg.mpr lo),
      mul_nonneg (add_nonneg ha hb) (sq_nonneg (x-n-1/2))]
  · refine ⟨⟨n+1,by omega⟩,?_⟩
    simp only [val,Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge e) (sub_nonneg.mpr hi.le),
      mul_nonneg (add_nonneg ha hb) (sq_nonneg (x-n-1/2))]

variable {N : Type} [Fintype N]
def energy (a : N → ℝ) := ∑ i, a i ^ 2
def fee (a : N → ℝ) := ∑ i, (a i - 3) ^ 2
def bil (M : N → N → ℝ) (a b : N → ℝ) := ∑ i, ∑ j, a i * b j * M i j

theorem round_sum (size : Fintype.card N = 256) (x c : N → ℝ) (A B C : ℝ)
    (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ 48) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (bound : ∀ a : N → Digit, (∑ i, c i * val (a i)) ≤
      A * energy (val ∘ a) + B * fee (val ∘ a) + C) :
    (∑ i, c i * x i) ≤ A * (energy x + 64) + B * (fee x + 64) + C := by
  choose a he using fun i => digit_round (x i) (c i) A B (hx i) (h i) ha hb
  have e := sum_le_sum (s := univ) fun i _ => he i
  simp only [sum_sub_distrib,← mul_sum,sum_add_distrib,sum_const,card_univ,size,
    nsmul_eq_mul,Nat.cast_ofNat] at e
  have d := bound a
  simp only [energy,fee,Function.comp_apply] at d ⊢
  linarith only [d,e]

theorem interpolate (size : Fintype.card N = 256) (M : N → N → ℝ) (A B C : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (bound : ∀ a b : N → Digit, bil M (val ∘ a) (val ∘ b) ≤
      A * energy (val ∘ a) * energy (val ∘ b) + B * (fee (val ∘ a) + fee (val ∘ b)) + C)
    (x y : N → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (xx : ∀ i, x i ≤ 48) (yy : ∀ i, y i ≤ 48) :
    bil M x y ≤ A * (energy x+64) * (energy y+64) + B * (fee x + fee y + 128) + C := by
  have left (b : N → ℝ) (a : N → ℝ) : bil M a b =
      ∑ i, (∑ j, b j * M i j) * a i := by
    simp only [bil,sum_mul]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have right (a : N → ℝ) (b : N → ℝ) : bil M a b =
      ∑ j, (∑ i, a i * M i j) * b j := by
    simp only [bil,sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [right]
  have ep : 0 ≤ energy x := sum_nonneg fun i _ => sq_nonneg _
  refine (round_sum size y _ (A*(energy x+64)) B (B*(fee x+64)+C)
    hy yy (by positivity) hb ?_).trans_eq (by ring)
  intro b
  change (∑ j, (∑ i, x i * M i j) * (val ∘ b) j) ≤ _
  rw [← right,left]
  have eb : 0 ≤ energy (val ∘ b) := sum_nonneg fun i _ => sq_nonneg _
  refine (round_sum size x _ (A*energy (val ∘ b)) B (B*fee (val ∘ b)+C)
    hx xx (by positivity) hb ?_).trans_eq (by ring)
  intro a
  have t := bound a b
  rw [left] at t
  exact t.trans_eq (by ring)

end HB.Grid
