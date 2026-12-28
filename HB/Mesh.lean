module
public import HB.Coarse
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Sparse
open Grid

variable {N : Type} [Fintype N] {q : ℕ} [NeZero q]
theorem ceil_vec (r : ℕ) (hr : 2 ≤ r) (size : Fintype.card N = r^2)
    (x : N → ℝ) (hx : unitVec x) :
    ∃ a : Mesh N, (∀ i, r*|x i| ≤ read a i) ∧
      energy (read a) ≤ 4*(Fintype.card N:ℝ) ∧ (∑ i, read a i) ≤ 2*(Fintype.card N:ℝ) := by
  have b (i) : ⌈r * |x i|⌉₊ < Fintype.card N := by
    rw [size]
    have e : |x i| ≤ 1 := by nlinarith [hx.sq_le i,sq_abs (x i)]
    exact lt_of_le_of_lt (Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) r))) (by nlinarith)
  let a := fun i => (⟨_,b i⟩ : Fin (Fintype.card N))
  have h (i) : read a i ^ 2 ≤ 2*(r:ℝ)^2*x i^2 + 2 := by
    have h1 : read a i < r*|x i| + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 := pow_le_pow_left₀ (show 0 ≤ read a i from Nat.cast_nonneg _) h1.le 2
    have h3 : ((r:ℝ)*|x i|)^2 = r^2*x i^2 := by rw [mul_pow,sq_abs]
    nlinarith [sq_nonneg ((r:ℝ)*|x i|-1)]
  have he : energy (read a) ≤ 4*(Fintype.card N:ℝ) := by
    refine (sum_le_sum (s := univ) fun i _ => h i).trans_eq ?_
    rw [sum_add_distrib,← mul_sum,show ∑ i,x i^2 = 1 from hx,sum_const,card_univ,size]
    push_cast
    ring
  refine ⟨a,fun i => Nat.le_ceil _,he,?_⟩
  have c := sum_mul_sq_le_sq_mul_sq univ (fun _ : N => (1:ℝ)) (read a)
  simp only [one_pow,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at c
  unfold energy at he
  nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (Fintype.card N))]

theorem norm (r A : ℕ) (hr : 2 ≤ r) (size : Fintype.card N = r^2)
    (qa : Fintype.card N = q*A) (z : Query N q) (d : Rec N → Fin q)
    (h : ∀ a b : Mesh N, pay z d (read a) (read b) ≤ (A:ℝ)^2)
    (x y : N → ℝ) (hx : unitVec x) (hy : unitVec y) :
    bil (mat z d) (fun i => |x i|) (fun i => |y i|) ≤ 8*(A:ℝ) := by
  obtain ⟨a,ha,ea,sa⟩ := ceil_vec r hr size x hx
  obtain ⟨b,hb,eb,sb⟩ := ceil_vec r hr size y hy
  let n := (Fintype.card N:ℝ)
  have pos : 0 < r := by omega
  have hn : 0 < n := by unfold n; rw [size]; positivity
  have hq : 0 < (q:ℝ) := by exact_mod_cast (NeZero.pos q)
  have eq : n = q*(A:ℝ) := by unfold n; exact_mod_cast qa
  have p (c : Mesh N) : 0 ≤ ∑ i, read c i := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have e (c : Mesh N) : 0 ≤ energy (read c) := sum_nonneg fun _ _ => sq_nonneg _
  have s := mul_le_mul sa sb (p b) (by positivity)
  have u := mul_le_mul ea eb (e b) (by positivity)
  have ht := h a b
  unfold pay at ht
  field_simp at ht
  change _ ≤ 2*n*(2*n) at s
  change _ ≤ 4*n*(4*n) at u
  rw [eq] at s u
  have high : bil (mat z d) (read a) (read b) ≤ n*(8*A) := by
    apply le_of_mul_le_mul_left _ hq
    rw [eq]
    nlinarith only [ht,s,u,sq_nonneg ((q:ℝ)*A)]
  apply le_of_mul_le_mul_left _ hn
  refine le_trans ?_ high
  unfold n
  rw [size,Nat.cast_pow]
  simp only [bil,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [show (r:ℝ)^2*(|x i| * |y j| * mat z d i j) =
    (r*|x i|)*(r*|y j|)*mat z d i j by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (ha i) (hb j) (by positivity)
    (Nat.cast_nonneg _)) (by unfold mat mark; split <;> norm_num)

end HB.Sparse
