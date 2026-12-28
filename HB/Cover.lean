module
public import HB.Basic

@[expose] public section
noncomputable section
open Finset Real Fintype
open scoped Classical
namespace HB

def listSize (m l : ℕ) := ⌈(m : ℝ)^l * (2 * l * lg m + 1)⌉₊

private theorem union_exp {m : ℕ} (hm : 0 < m) (l : ℕ) :
    ((m : ℝ)^l)^2 * exp (-(1 / (m : ℝ)^l)) ^ listSize m l < 1 := by
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  have ml : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have h : log m ≤ lg m := by
    apply (le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).2
    exact mul_le_of_le_one_right (log_nonneg ml) (by
      linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  have a : 2 * (l : ℝ) * log m < listSize m l / (m : ℝ)^l := by
    apply (lt_div_iff₀ (by positivity : 0 < (m : ℝ)^l)).2
    apply lt_of_lt_of_le _ (Nat.le_ceil _)
    rw [mul_comm ((m : ℝ)^l)]
    exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  rw [← exp_nat_mul, ← exp_log (by positivity : 0 < ((m : ℝ)^l)^2),
    ← exp_add, log_pow, log_pow, exp_lt_one_iff]
  push_cast
  rw [mul_neg, ← mul_div_assoc, mul_one]
  linarith

variable {E : Type} [Fintype E] {l : ℕ}
abbrev Word (E : Type) (l : ℕ) := Fin l → E
abbrev Shuffle (l : ℕ) := Equiv.Perm (Fin l)

def SameType (x y : Word E l) : Prop :=
  ∀ a : E, card {i // x i = a} = card {i // y i = a}

private theorem hits (x y : Word E l) (h : SameType x y) :
    (card (Shuffle l) : ℝ) ≤ (card (Word E l) : ℝ) *
      ∑ σ₀ : Shuffle l, if y ∘ σ₀ = x then (1 : ℝ) else 0 := by
  let e := fun a => Fintype.equivOfCardEq (h a)
  let τ : Shuffle l := Equiv.ofFiberEquiv e
  have ht : y ∘ τ = x := funext (Equiv.ofFiberEquiv_map e)
  let N := fun z : Word E l => ∑ σ₀ : Shuffle l, if y ∘ σ₀ = z then (1 : ℝ) else 0
  have le (z : Word E l) : N z ≤ N x := by
    by_cases hz : ∃ σ : Shuffle l, y ∘ σ = z
    · obtain ⟨σ,rfl⟩ := hz
      apply le_of_eq
      apply Fintype.sum_equiv (Equiv.mulRight (σ⁻¹ * τ))
      intro σ₀
      have iff : y ∘ σ₀ = y ∘ σ ↔ y ∘ (σ₀ * (σ⁻¹ * τ)) = x := by
        rw [← ht]
        constructor
        · intro he
          funext i
          simpa [Function.comp_def] using congrFun he (σ.symm (τ i))
        · intro he
          funext i
          simpa [Function.comp_def] using congrFun he (τ.symm (σ i))
      exact if_congr iff rfl rfl
    · simp only [not_exists] at hz
      have nz : N z = 0 := by simp [N, hz]
      rw [nz]
      exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
  calc
    _ = ∑ z, N z := by
      unfold N
      rw [Finset.sum_comm]
      simp
    _ ≤ ∑ _z : Word E l, N x := sum_le_sum fun z _ => le z
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

private theorem missed [Nonempty E] (x y : Word E l) (h : SameType x y) (t : ℕ) :
    (∑ a : Fin t → Shuffle l, ∏ i, if y ∘ a i = x then (0 : ℝ) else 1) ≤
      ((card (Shuffle l) : ℝ) * exp (-(1 / (card E : ℝ)^l)))^t := by
  have hp : 0 < (card E : ℝ)^l := by positivity
  have H := hits x y h
  simp only [Word, card_fun, Fintype.card_fin, Nat.cast_pow] at H
  rw [← Fintype.prod_sum (κ := fun _ : Fin t => Shuffle l) (fun (_ : Fin t) (σ₀ : Shuffle l) =>
    if y ∘ σ₀ = x then (0 : ℝ) else 1), prod_const, card_univ, Fintype.card_fin]
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by split <;> norm_num)
  calc
    _ = (card (Shuffle l) : ℝ) - ∑ σ₀ : Shuffle l, if y ∘ σ₀ = x then (1 : ℝ) else 0 := by
      conv_rhs => lhs; rw [← mul_one (card (Shuffle l) : ℝ), ← nsmul_eq_mul, ← card_univ, ← sum_const]
      rw [← sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split <;> norm_num
    _ ≤ (card (Shuffle l) : ℝ) * (-(1 / (card E : ℝ)^l) + 1) := by
      rw [mul_add, mul_one, mul_neg, ← mul_div_assoc, mul_one]
      linarith [(div_le_iff₀ hp).2 (by rw [mul_comm]; exact H :
        (card (Shuffle l) : ℝ) ≤ (∑ σ₀ : Shuffle l, if y ∘ σ₀ = x then (1 : ℝ) else 0) * (card E : ℝ)^l)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)

/-- Lemma 2. A fixed family of permutations covers all equal-type ordered pairs. -/
theorem covering [Nonempty E] (l : ℕ) :
    ∃ a : Fin (listSize (card E) l) → Shuffle l,
      ∀ x y : Word E l, SameType x y → ∃ i, ∀ s, x s = y (a i s) := by
  let t := listSize (card E) l
  let cost := fun (a : Fin t → Shuffle l) (x y : Word E l) =>
    if SameType x y then ∏ i, if y ∘ a i = x then (0 : ℝ) else 1 else 0
  let c := (card (Shuffle l) : ℝ) * exp (-(1 / (card E : ℝ)^l))
  have hc (x y : Word E l) : ∑ a, cost a x y ≤ c^t := by
    by_cases h : SameType x y
    · simp only [cost, h]
      exact missed x y h t
    · simp [cost, h]
      unfold c
      positivity
  by_contra! bad
  have lb (a : Fin t → Shuffle l) : 1 ≤ ∑ x, ∑ y, cost a x y := by
    obtain ⟨x,y,h,k⟩ := bad a
    have hk (i : Fin t) : y ∘ a i ≠ x := by
      obtain ⟨s,hs⟩ := k i
      exact fun he => hs (congrFun he s).symm
    have nn (x y : Word E l) : 0 ≤ cost a x y := by
      unfold cost
      split
      · exact prod_nonneg fun _ _ => by split <;> norm_num
      · exact le_rfl
    calc
      _ = cost a x y := by simp [cost,h,hk]
      _ ≤ ∑ z, cost a x z := single_le_sum (fun z _ => nn x z) (mem_univ y)
      _ ≤ _ := single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => nn u v) (mem_univ x)
  have lo := sum_le_sum (s := univ) (fun a _ => lb a)
  rw [sum_comm] at lo
  have hi := lo.trans (show (∑ x, ∑ a, ∑ y, cost a x y) ≤ ∑ _x : Word E l, ∑ _y : Word E l, c^t from
    sum_le_sum fun x _ => by
      rw [sum_comm]
      exact sum_le_sum fun y _ => hc x y)
  simp only [sum_const, card_univ, nsmul_eq_mul, Word, card_fun, Fintype.card_fin,
    Nat.cast_pow, mul_one] at hi
  have u := mul_lt_mul_of_pos_left (union_exp (card_pos (α := E)) l)
    (by positivity : 0 < (card (Shuffle l) : ℝ)^t)
  unfold c at hi
  rw [mul_pow] at hi
  change _ * (_ * _ ^ t) < _ at u
  linarith

end HB
