module
public import HB.Pairing

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB
variable {E I : Type} [Fintype E] [Fintype I] {n : ℕ}

theorem Law.iid_prod (p : Law E) (f : Fin n → E → ℝ) :
    (p.iid n).mean (fun w => ∏ i, f i (w i)) = ∏ i, p.mean (f i) := by
  simp only [Law.mean, Law.iid, ← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => E) (fun i v => p.p v * f i v)).symm

theorem Law.iid_one (p : Law E) (f : E → ℝ) (i : Fin n) :
    (p.iid n).mean (fun w => f (w i)) = p.mean f := by
  have a := p.iid_prod (fun j v => if i = j then f v else 1)
  simp only [Fintype.prod_ite_eq] at a
  rw [a,prod_eq_single i]
  · simp
  · intro b _ h
    simp [Ne.symm h]
  · simp

theorem Law.iid_zero (p : Law E) {f : E → ℝ} (hf : p.mean f = 0)
    (i j : Fin n) (ne : i ≠ j) :
    (p.iid n).mean (fun w => f (w i) * f (w j)) = 0 := by
  have a := p.iid_prod (fun k v => (if i = k then f v else 1) * (if j = k then f v else 1))
  simp only [prod_mul_distrib,Fintype.prod_ite_eq] at a
  rw [a]
  exact prod_eq_zero (mem_univ i) (by simp [Ne.symm ne,hf])

theorem Law.variance (p : Law E) {f : E → ℝ} (hf : p.mean f = 0)
    (e : I ↪ Fin n) (s : I → ℝ) (hs : ∀ i, s i ^ 2 = 1) :
    (p.iid n).mean (fun w => (∑ i, s i * f (w (e i)))^2) =
      (Fintype.card I : ℝ) * p.mean (fun v => f v ^ 2) := by
  simp only [sq, sum_mul_sum]
  rw [Law.mean_sum (p.iid n) (fun i w => ∑ j, s i * f (w (e i)) * (s j * f (w (e j)))),
    ← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_congr rfl
  intro i _
  rw [Law.mean_sum (p.iid n) (fun j w => s i * f (w (e i)) * (s j * f (w (e j))))]
  rw [sum_eq_single i]
  · refine Eq.trans ?_ (p.iid_one (fun v => f v * f v) (e i))
    apply Law.mean_congr
    intro w _
    rw [← sq,mul_pow,hs,one_mul,sq]
  · intro j _ h
    have t := p.iid_zero hf (e i) (e j) (e.injective.ne (Ne.symm h))
    rw [← mul_zero (s i * s j),← t]
    unfold Law.mean
    rw [mul_sum]
    apply sum_congr rfl; intros; ring
  · simp

theorem Law.mean_absolute (p : Law E) (f : E → ℝ) :
    p.mean (fun v => |f v|) ≤ √(p.mean fun v => f v ^ 2) := by
  let a := p.mean (fun v => |f v|)
  have h : 0 ≤ p.mean (fun v => (|f v| - a)^2) :=
    sum_nonneg fun i _ => mul_nonneg (p.nonneg _) (sq_nonneg _)
  have e : p.mean (fun v => (|f v| - a)^2) =
      p.mean (fun v => f v ^ 2) - 2 * a * a + a^2 := by
    calc
      _ = p.mean (fun v => f v ^ 2) - 2 * a * p.mean (fun v => |f v|) + p.mean (fun _ => a^2) := by
        unfold Law.mean
        rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        simp only [sub_sq,sq_abs]
        ring
      _ = _ := by rw [Law.mean_const]
  apply le_sqrt_of_sq_le
  change a^2 ≤ _
  linarith

end HB
