module
public import HB.Model

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB
variable {Ω A B C : Type} [Fintype Ω] (p : Law Ω)

theorem Law.mass_nn (f : Ω → A) (a : A) : 0 ≤ p.mass f a :=
  sum_nonneg fun i _ => by split <;> simp [p.nonneg]

theorem Law.mass_pos (f : Ω → A) (i : Ω) (h : 0 < p.p i) :
    0 < p.mass f (f i) := by
  unfold Law.mass
  exact lt_of_lt_of_le (by simpa using h : 0 < if f i = f i then p.p i else 0)
    (single_le_sum (f := fun j => if f j = f i then p.p j else 0) (fun j _ => by split <;> simp [p.nonneg]) (mem_univ i))

theorem Law.mass_sum [Fintype A] (f : Ω → A) (g : A → ℝ) :
    ∑ a, p.mass f a * g a = p.mean (fun i => g (f i)) := by
  simp only [Law.mass, Finset.sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp [Law.mean]

@[simp] theorem Law.mass_total [Fintype A] (f : Ω → A) : ∑ a, p.mass f a = 1 := by
  simpa [Law.mean, p.total] using p.mass_sum f (fun _ => 1)

theorem Law.marginal [Fintype A] (f : Ω → A) (g : Ω → B) (b : B) :
    ∑ a, p.mass (fun i => (f i,g i)) (a,b) = p.mass g b := by
  unfold Law.mass
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : g i = b <;> simp [h]

theorem Law.mean_congr {f g : Ω → ℝ} (h : ∀ i, 0 < p.p i → f i = g i) :
    p.mean f = p.mean g := by
  apply sum_congr rfl
  intro i _
  rcases (p.nonneg i).eq_or_lt with he|hp
  · simp [← he]
  · rw [h i hp]

@[simp] theorem Law.mean_const (r : ℝ) : p.mean (fun _ => r) = r := by
  rw [Law.mean, ← sum_mul, p.total, one_mul]

theorem Law.mean_mono {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) :
    p.mean f ≤ p.mean g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

theorem Law.mean_le {f : Ω → ℝ} {r : ℝ} (h : ∀ i, f i ≤ r) :
    p.mean f ≤ r := (p.mean_mono h).trans_eq (p.mean_const _)

def Law.given [Fintype A] [Nonempty A] (f : Ω → A) (g : Ω → B) (b : B) : Law A where
  p a := if p.mass g b = 0 then 1 / Fintype.card A else
    p.mass (fun i => (f i,g i)) (a,b) / p.mass g b
  nonneg a := by
    split
    · positivity
    · exact div_nonneg (p.mass_nn _ _) (p.mass_nn _ _)
  total := by
    by_cases h : p.mass g b = 0
    · simp [h, Fintype.card_ne_zero]
    · simp [h, ← sum_div, p.marginal, div_self]

theorem Law.given_pos [Fintype A] [Nonempty A] (f : Ω → A) (g : Ω → B)
    (i : Ω) (h : 0 < p.p i) : 0 < (p.given f g (g i)).p (f i) := by
  simp only [Law.given, (p.mass_pos g i h).ne', ↓reduceIte]
  exact div_pos (p.mass_pos (fun j => (f j,g j)) i h) (p.mass_pos g i h)

theorem cond_eq [Fintype A] [Nonempty A] (f : Ω → A) (g : Ω → B) :
    cond p f g = p.mean fun i => -lg ((p.given f g (g i)).p (f i)) := by
  unfold cond H Law.mean
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases (p.nonneg i).eq_or_lt with he|hp
  · simp [← he]
  · have h₁ := p.mass_pos g i hp
    have h₂ := p.mass_pos (fun j => (f j,g j)) i hp
    simp only [Law.given, h₁.ne', ↓reduceIte, lg, logb_div h₂.ne' h₁.ne']
    ring

theorem Law.some_pos : ∃ i, 0 < p.p i := by
  by_contra! h
  have e := sum_nonpos (s := univ) (fun i _ => h i)
  rw [p.total] at e
  norm_num at e

/-- Tangent bound for a subnormalized reference weight, in bits. -/
theorem gibbs (b : Ω → ℝ) (hn : ∀ i, 0 ≤ b i)
    (hs : ∀ i, 0 < p.p i → 0 < b i) {r : ℝ} (hr : ∑ i, b i ≤ r) :
    p.mean (fun i => lg (b i) - lg (p.p i)) ≤ lg r := by
  obtain ⟨j,hj⟩ := p.some_pos
  have rp := lt_of_lt_of_le (hs j hj) ((single_le_sum (fun i _ => hn i) (mem_univ j)).trans hr)
  have lp : 0 < log 2 := log_pos (by norm_num)
  have point (i : Ω) :
      p.p i * (lg (b i) - lg (p.p i)) ≤
      p.p i * lg r + (b i / r - p.p i) / log 2 := by
    rcases (p.nonneg i).eq_or_lt with he|hp
    · simp only [← he, zero_mul, sub_zero, zero_add]
      exact div_nonneg (div_nonneg (hn i) rp.le) lp.le
    have bp := hs i hp
    have t := log_le_sub_one_of_pos (div_pos bp (mul_pos rp hp))
    rw [log_div bp.ne' (mul_pos rp hp).ne', log_mul rp.ne' hp.ne'] at t
    have t' := mul_le_mul_of_nonneg_left t hp.le
    rw [mul_sub, mul_sub, mul_one, show p.p i * (b i / (r * p.p i)) = b i / r by field_simp] at t'
    unfold lg logb
    rw [Nat.cast_ofNat, ← sub_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact (div_le_div_iff_of_pos_right lp).mpr (by linarith)
  apply (sum_le_sum (s := univ) fun i _ => point i).trans
  rw [sum_add_distrib, ← sum_mul, ← sum_div, sum_sub_distrib, ← sum_div, p.total, one_mul]
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((div_le_one rp).mpr hr)) lp.le)

end HB
