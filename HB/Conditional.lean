module
public import HB.Entropy

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB
variable {Ω A B C D : Type} [Fintype Ω] (p : Law Ω)

theorem H_congr {f : Ω → A} {g : Ω → B} (h : ∀ i j, f i = f j ↔ g i = g j) :
    H p f = H p g := by
  apply p.mean_congr
  intro i _
  simp only [Law.mass,h]

theorem cond_congr {f : Ω → A} {g : Ω → B} {a : Ω → C} {b : Ω → D}
    (h : ∀ i j, f i = f j ↔ g i = g j) (k : ∀ i j, a i = a j ↔ b i = b j) :
    cond p f a = cond p g b := by
  unfold cond
  rw [H_congr p k]
  exact congrArg (· - H p b) (H_congr p fun i j => by simp [h,k])

theorem cond_chain (f : Ω → A) (g : Ω → B) (a : Ω → C) :
    cond p (fun i => (f i,g i)) a =
      cond p g a + cond p f (fun i => (g i,a i)) := by
  unfold cond
  rw [H_congr p (f := fun i => ((f i,g i),a i)) (g := fun i => (f i,g i,a i))
    (by intros; simp [and_assoc])]
  ring

def Law.push [Fintype A] (f : Ω → A) : Law A :=
  ⟨p.mass f,p.mass_nn f,p.mass_total f⟩

theorem Law.push_mean [Fintype A] (f : Ω → A) (g : A → ℝ) :
    (p.push f).mean g = p.mean (fun i => g (f i)) := p.mass_sum f g

theorem Law.given_mean [Fintype A] [Nonempty A] (f : Ω → A) (g : Ω → B)
    (b : B) (hb : 0 < p.mass g b) (k : A → ℝ) :
    (p.given f g b).mean k =
      (∑ i, if g i = b then p.p i * k (f i) else 0) / p.mass g b := by
  simp only [Law.mean, Law.given, hb.ne', ↓reduceIte, div_mul_eq_mul_div, ← sum_div]
  congr 1
  simp only [Law.mass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : g i = b <;> simp [h]

theorem Law.tower [Fintype A] [Nonempty A] [Fintype B] (f : Ω → A) (g : Ω → B)
    (k : B → A → ℝ) :
    p.mean (fun i => (p.given f g (g i)).mean (k (g i))) =
    p.mean (fun i => k (g i) (f i)) := by
  rw [← p.mass_sum g (fun b => (p.given f g b).mean (k b))]
  calc
    _ = ∑ b, ∑ i, if g i = b then p.p i * k b (f i) else 0 := by
      apply sum_congr rfl
      intro b _
      rcases (p.mass_nn g b).eq_or_lt with he|hb
      · rw [← he, zero_mul]
        symm
        apply sum_eq_zero
        intro i _
        by_cases h : g i = b
        · subst b
          have hz : p.p i = 0 := le_antisymm (le_of_not_gt fun hi =>
            (p.mass_pos g i hi).ne he) (p.nonneg _)
          simp [hz]
        · simp [h]
      · rw [p.given_mean f g b hb, mul_div_cancel₀ _ hb.ne']
    _ = _ := by rw [sum_comm]; simp [Law.mean]

theorem cond_split [Fintype A] [Nonempty A] [Fintype B] (f : Ω → A) (g : Ω → B)
    (k : B → A → C) :
    cond p (fun i => k (g i) (f i)) g =
      p.mean (fun i => H (p.given f g (g i)) (k (g i))) := by
  unfold H cond
  unfold H
  rw [p.tower f g (fun b a => -lg ((p.given f g b).mass (k b) (k b a)))]
  unfold Law.mean
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases (p.nonneg i).eq_or_lt with he|hi
  · simp [← he]
  have hg := p.mass_pos g i hi
  let z := fun j => (k (g j) (f j),g j)
  have hm : (p.given f g (g i)).mass (k (g i)) (k (g i) (f i)) =
      p.mass z (z i) / p.mass g (g i) := by
    have eq := p.given_mean f g (g i) hg (fun a =>
      if k (g i) a = k (g i) (f i) then 1 else 0)
    simp only [Law.mean, mul_ite, mul_one, mul_zero] at eq
    unfold Law.mass
    rw [eq]
    congr 1
    apply sum_congr rfl
    intro j _
    by_cases h : g j = g i <;> simp [z,h]
  simp only [hm, lg, logb_div (p.mass_pos z i hi).ne' hg.ne']
  unfold z
  ring

theorem cond_test [Fintype A] [Fintype B] (f : Ω → A) (g : Ω → B)
    (k : B → A → ℝ) (kn : ∀ b a, 0 ≤ k b a)
    (kp : ∀ i, 0 < p.p i → 0 < k (g i) (f i))
    {r : ℝ} (kt : ∀ b, ∑ a, k b a ≤ r) :
    cond p f g ≤ p.mean (fun i => -lg (k (g i) (f i))) + lg r := by
  let z := fun i => (f i,g i)
  let b := fun a : A × B => k a.2 a.1 * p.mass g a.2
  have bn (a) : 0 ≤ b a := mul_nonneg (kn _ _) (p.mass_nn _ _)
  have bp (a) (ha : 0 < (p.push z).p a) : 0 < b a := by
    by_cases h : ∃ i, 0 < p.p i ∧ z i = a
    · obtain ⟨i,hi,rfl⟩ := h
      exact mul_pos (kp i hi) (p.mass_pos g i hi)
    · exfalso
      apply ha.not_ge
      apply sum_nonpos
      intro i _
      split
      · next he => exact le_of_not_gt fun hi => h ⟨i,hi,he⟩
      · exact le_rfl
  have bt : ∑ a, b a ≤ r := by
    rw [Fintype.sum_prod_type, sum_comm]
    calc
      _ ≤ ∑ a, r * p.mass g a := by
        apply sum_le_sum
        intro a _
        unfold b
        dsimp
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (kt _) (p.mass_nn _ _)
      _ = _ := by rw [← mul_sum, p.mass_total, mul_one]
  have t := gibbs (p.push z) b bn bp bt
  rw [Law.push_mean] at t
  rw [← sub_le_iff_le_add']
  refine le_trans (le_of_eq ?_) t
  unfold cond H Law.mean
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases (p.nonneg i).eq_or_lt with he|hi
  · simp [← he]
  simp only [b,z,Law.push,lg,logb_mul (kp i hi).ne' (p.mass_pos g i hi).ne']
  ring

end HB
