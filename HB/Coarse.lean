module
public import HB.Sparse
public import HB.Typical
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Sparse
open Grid

variable {N : Type} [Fintype N] {q : ℕ} [NeZero q]
abbrev Query (N : Type) (q : ℕ) := Fin q × Bool × (N → N) × (N → N)
def recAt (z : Query N q) (i : N × N) : Rec N :=
  turn z.2.1 (i,(z.2.2.1 i.1,z.2.2.2 i.2))
def mat (z : Query N q) (d : Rec N → Fin q) (i j : N) := mark z.1 (d (recAt z (i,j)))
def pay (z : Query N q) (d : Rec N → Fin q) (a b : N → ℝ) :=
  (1/(q:ℝ)) * (bil (mat z d) a b - (1/q)*(∑ i, a i)*(∑ j, b j)) -
    ((1/(q:ℝ))^2 * energy a * energy b)/8

theorem exponential (hq : 1 < q) (z : Query N q) (x y : N → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (pool q (Rec N)).mean (fun d => exp (pay z d x y)) ≤ 1 := by
  let w := fun i : N × N => (1/(q:ℝ))*x i.1*y i.2
  have h := grouped hq z.1 (recAt z) w
    (fun i => mul_nonneg (mul_nonneg (by positivity) (hx _)) (hy _)) 1 (by
      intro k
      apply card_le_one.mpr
      intro i hi j hj
      simp only [mem_filter] at hi hj
      exact inject ((0 : Color),z.2) (hi.2.trans hj.2.symm))
  have e (d : Rec N → Fin q) : (∑ i, w i * (mark z.1 (d (recAt z i)) - 1/q)) =
      1/(q:ℝ) * (bil (mat z d) x y - (1/q)*(∑ i, x i)*(∑ j, y j)) := by
    rw [Fintype.sum_prod_type,mul_sum _ (fun i => x i),sum_mul]
    simp only [bil,mat,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [w]; ring
  have r : (∑ i, w i ^ 2) = (1/(q:ℝ))^2 * energy x * energy y := by
    rw [Fintype.sum_prod_type]
    simp only [w,mul_pow,energy,← mul_sum]
    rw [← sum_mul,← mul_sum]
  simp only [e,r,Nat.cast_one,one_mul] at h
  simp only [pay,exp_sub,Law.mean,← mul_div_assoc,← sum_div,div_le_iff₀ (exp_pos _),one_mul]
  exact h

abbrev Mesh (N : Type) [Fintype N] := N → Fin (Fintype.card N)
def read (a : Mesh N) (i : N) : ℝ := (a i).val

theorem lottery (hq : 1 < q) (A : ℕ)
    (cost : (q:ℝ)*2*(Fintype.card N:ℝ)^(4*Fintype.card N) < exp ((A:ℝ)^2)) :
    ∃ d : Rec N → Fin q, ∀ (z : Query N q) (a b : Mesh N),
      pay z d (read a) (read b) ≤ (A:ℝ)^2 := by
  let t := fun d (z : Query N q) (a b : Mesh N) => exp (pay z d (read a) (read b))
  let f := fun d => ∑ z, ∑ a, ∑ b, t d z a b
  obtain ⟨d,hd⟩ := (pool q (Rec N)).min_le f
  have h : f d ≤ exp ((A:ℝ)^2) := by
    refine hd.trans ?_
    unfold f
    simp only [Law.mean_sum]
    refine le_trans (sum_le_sum fun z _ => sum_le_sum fun a _ => sum_le_sum fun b _ =>
      exponential hq z (read a) (read b) (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)) ?_
    refine le_trans (le_of_eq ?_) cost.le
    simp only [sum_const,card_univ,nsmul_eq_mul,Mesh,Query,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [mul_comm 4,pow_mul]
    ring
  refine ⟨d,fun z a b => exp_le_exp.mp (le_trans ?_ h)⟩
  exact (single_le_sum (f := t d z a) (fun i _ => (exp_pos _).le) (mem_univ b)).trans
    ((single_le_sum (f := fun a => ∑ b, t d z a b)
      (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) (mem_univ a)).trans
      (single_le_sum (f := fun z => ∑ a, ∑ b, t d z a b)
        (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) (mem_univ z)))
end HB.Sparse
