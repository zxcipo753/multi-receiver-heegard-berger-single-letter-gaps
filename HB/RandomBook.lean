module
public import HB.Typical

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Typical
variable {Ω X Z : Type} [Fintype Ω] [Fintype X] [Fintype Z]
  (p : Law Ω) (x : Ω → X) (z : Ω → Z)

theorem miss_bound (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (m : ℕ) (hm : 0 < m) :
    a^m * (1-a) ≤ 1 / m := by
  have h : ∑ i ∈ range m, a^m * (1-a) ≤ ∑ i ∈ range m, a^i * (1-a) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one ha hb (mem_range.mp hi).le) (sub_nonneg.mpr hb)
  rw [sum_const,card_range,nsmul_eq_mul,← sum_mul,geom_sum_mul_neg] at h
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < m),mul_comm]
  exact h.trans (sub_le_self _ (by positivity))

theorem change_law (T : ℝ) (g : X → Z → Prop)
    (hg : ∀ u v, g u v →
      p.mass (fun o => (x o,z o)) (u,v) ≤ T * p.mass x u * p.mass z v)
    (f : X → ℝ) (hf : ∀ u, 0 ≤ f u) :
    p.mean (fun o => if g (x o) (z o) then f (x o) else 0) ≤
      T * (p.push x).mean (fun u => f u * (1 - (p.push z).mean fun v => miss (g u v))) := by
  rw [← p.mass_sum (fun o => (x o,z o)) (fun a => if g a.1 a.2 then f a.1 else 0),
    Fintype.sum_prod_type,Law.mean,mul_sum]
  apply sum_le_sum
  intro u _
  rw [← (p.push z).mean_const 1,← Law.mean_sub,Law.mean,mul_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro v _
  by_cases h : g u v
  · simp only [h,↓reduceIte,miss,sub_zero,mul_one]
    refine (mul_le_mul_of_nonneg_right (hg _ _ h) (hf u)).trans_eq ?_
    simp only [Law.push]; ring
  · simp [miss,h]

theorem random_book (T : ℝ) (hT : 0 ≤ T) (g : X → Z → Prop)
    (hg : ∀ u v, g u v →
      p.mass (fun o => (x o,z o)) (u,v) ≤ T * p.mass x u * p.mass z v)
    (m : ℕ) (hm : 0 < m) :
    ∃ (enc : X → Fin m) (dec : Fin m → Z),
      p.mean (fun o => miss (g (x o) (dec (enc (x o))))) ≤
      p.mean (fun o => miss (g (x o) (z o))) + T / m := by
  let q := p.push z
  let f := fun u v => miss (g u v)
  let r := fun u => q.mean (f u)
  have hr (u) : 0 ≤ r u := by
    rw [← q.mean_const 0]
    exact q.mean_mono fun v => miss_nn _
  have hu (u) : r u ≤ 1 := q.mean_le fun _ => by unfold f miss; split <;> norm_num
  let cost := fun b : Word Z m => p.mean fun o => ∏ j, f (x o) (b j)
  obtain ⟨b,hb⟩ := (q.iid m).min_le cost
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  choose e _ he using fun u => exists_min_image univ (fun j => f u (b j)) univ_nonempty
  refine ⟨e,b,le_trans ?_ (hb.trans ?_)⟩
  · apply p.mean_mono
    intro o
    by_cases h : ∃ j, g (x o) (b j)
    · obtain ⟨j,hj⟩ := h
      refine (he (x o) j (mem_univ j)).trans ?_
      have eq : f (x o) (b j) = 0 := by simp [f,miss,hj]
      rw [eq]
      exact prod_nonneg fun _ _ => miss_nn _
    · simp [f,miss,not_exists.mp h]
  · unfold cost
    rw [Law.mean_comm (q.iid m) p (fun b o => ∏ j, f (x o) (b j))]
    have eq (o : Ω) : (q.iid m).mean (fun b => ∏ j, f (x o) (b j)) = r (x o)^m := by
      rw [Law.iid_prod (n := m) q (fun _ => f (x o))]
      simp [r]
    simp only [eq]
    let l := fun o => if g (x o) (z o) then r (x o)^m else 0
    have h₁ : p.mean (fun o => r (x o)^m) ≤ p.mean (fun o => miss (g (x o) (z o))) +
        p.mean l := by
      rw [← Law.mean_add]
      apply p.mean_mono
      intro o
      unfold miss l
      split
      · simp
      · simpa using pow_le_one₀ (hr (x o)) (hu (x o)) (n := m)
    apply h₁.trans
    refine add_le_add le_rfl ((change_law p x z T g hg (fun u => r u^m)
      (fun u => pow_nonneg (hr u) m)).trans ?_)
    rw [div_eq_mul_one_div T]
    exact mul_le_mul_of_nonneg_left ((p.push x).mean_le fun u =>
      miss_bound (r u) (hr u) (hu u) m hm) hT

end HB.Typical
