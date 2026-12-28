module
public import HB.Growth
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Family
open Groups Function

open Real

theorem weaken {I : Type} [Fintype I] {d : I → ℝ} {B a b : ℝ}
    (h : witness d B a) (le : b ≤ a) : witness d B b := by
  obtain ⟨Ω,X,A,Y,fo,fx,fa,fy,s,dem,sz,fin,gap⟩ := h
  exact ⟨Ω,X,A,Y,fo,fx,fa,fy,s,dem,sz,fin,(EReal.coe_le_coe_iff.mpr le).trans_lt gap⟩

theorem orders (D : ℝ) (hD : 0 ≤ D) (lt : D < 1) :
    (∃ B : ℕ, ∀ k : ℕ, 2 ≤ k → witness (fun _ : Fin k => D) B (k/3:ℝ)) ∧
    (∃ b : ℕ, ∀ k : ℕ, 2 ≤ k → witness (fun _ : Fin k => D) ((k:ℝ)^b)
      ((k:ℝ)*lg k/3)) := by
  have half (k : ℕ) (hk : 2 ≤ k) : (k:ℝ)/3 ≤ (k/2:ℕ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show k ≤ k/2*3 by omega)
  obtain ⟨B,hB⟩ := linear_family D hD lt
  obtain ⟨b,hb⟩ := polynomial_family D hD lt
  refine ⟨⟨B,fun k hk => weaken (hB k hk) (half k hk)⟩,⟨b,fun k hk => weaken (hb k hk) ?_⟩⟩
  have kp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have l : 1 ≤ lg k := lg_two.ge.trans (logb_le_logb_of_le (by norm_num) (by norm_num) kp)
  linarith [mul_le_mul_of_nonneg_right (half k hk) (by linarith : 0 ≤ lg k),
    Nat.cast_nonneg (α := ℝ) (k/2)]

variable {Ω X I : Type} {Y A : I → Type} [Fintype Ω] [Fintype X] [Fintype I] [Nonempty I]
    [∀ i, Fintype (Y i)] (s : Problem I Ω X Y A)

theorem envelope (d : I → ℝ) (B : ℝ) (h : ∀ i, (Fintype.card (Y i):ℝ) ≤ B) :
    L s d - Rstar s d ≤ C s d - Rstar s d ∧
    C s d - Rstar s d ≤ ((Fintype.card I * lg B : ℝ):EReal) := by
  refine ⟨EReal.sub_le_sub (list_le_common s d) le_rfl,(side_ceiling s d).trans
    (EReal.coe_le_coe_iff.mpr ?_)⟩
  have bound (i : I) : lg (Fintype.card (Y i)) ≤ lg B := by
    have ne : Nonempty (Y i) := ⟨s.y i s.law.some_pos.choose⟩
    exact logb_le_logb_of_le (by norm_num) (by positivity) (h i)
  simpa only [sum_const,card_univ,nsmul_eq_mul,sideBudget] using
    sum_le_sum (s := univ) (fun i _ => bound i)

theorem polynomial_upper (d : I → ℝ) (b : ℕ)
    (h : ∀ i, Fintype.card (Y i) ≤ Fintype.card I ^ b) :
    C s d - Rstar s d ≤ ((b * (Fintype.card I:ℝ) * lg (Fintype.card I):ℝ):EReal) := by
  refine (envelope s d ((Fintype.card I:ℝ)^b) (by intro i; exact_mod_cast h i)).2.trans_eq ?_
  unfold lg
  rw [logb_pow]
  congr 1
  ring

theorem theorem_three [∀ i, Fintype (A i)] (a : ∀ i, X → A i)
    (h : ∀ i, s.loss i = hamming (a i)) (d : I → ℝ) (hd : 0 ≤ d) :
    ((∀ i j, d i < 1 → d j < 1 → i = j) → C s d = L s d ∧ L s d = Rstar s d) ∧
    (∀ i j, i ≠ j → d i < 1 → d j < 1 → ∀ M : ℝ, ∃ B, witness d B M) ∧
    (∀ D : ℝ, 0 ≤ D → D < 1 → ∃ b : ℕ, ∀ k : ℕ, 2 ≤ k →
      witness (fun _ : Fin k => D) ((k:ℝ)^b) ((k/2:ℕ)*(lg k+1))) :=
  ⟨few_active s a h d,fun i j ne hi hj => unbounded d hd i j ne hi hj,polynomial_family⟩

end HB.Family
