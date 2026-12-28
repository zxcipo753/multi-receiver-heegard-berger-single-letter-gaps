module
public import HB.Thinning

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB.Hash.Param
variable {U X Ω : Type} [Fintype U] [Fintype X] [Fintype Ω] {m : ℕ}
  (a : Param m)
open Typical

theorem full (ha : a.alpha = 1) (k : Law U) :
    (a.book U).mean (fun h => (1 - k.mean (fun i => a.weight (h i)))^2) = 0 := by
  refine Eq.trans ?_ ((a.book U).mean_const 0)
  apply Law.mean_congr
  intro h hh
  have e (i : U) : h i ≠ none := by
    intro hi
    have t : (a.book U).p h = 0 := prod_eq_zero (mem_univ i)
      (show a.coin.p (h i) = 0 by simp [hi,coin,ha])
    exact hh.ne' t
  simp [weight,e,ha]

theorem loss_min (k : Law U) (f w : U → ℝ) (hf : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (i : U) (hi : ∀ j, f i ≤ f j) :
    f i ≤ (1 - k.mean w)^2 + 2 * k.mean (fun j => w j * f j) := by
  have h : 0 ≤ k.mean w := (k.mean_const 0).symm.le.trans (k.mean_mono fun j => hw j)
  have e : k.mean w * f i ≤ k.mean (fun j => w j * f j) := by
    rw [mul_comm,← Law.mean_scale]
    apply Law.mean_mono
    intro j; rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hi j) (hw j)
  nlinarith only [e,sq_nonneg (1 - k.mean w),mul_nonneg (sq_nonneg (1 - k.mean w))
    (sub_nonneg.mpr (hu i)),mul_nonneg (sq_nonneg (k.mean w)) (hf i)]

theorem choose_action (k : Law U) (B : ℝ) (hb : 0 ≤ B)
    (f : (U → Option (Fin m)) → U → ℝ) (hf : ∀ h i, 0 ≤ f h i) (hu : ∀ h i, f h i ≤ 1)
    (e : (U → Option (Fin m)) → U) (he : ∀ h j, f h (e h) ≤ f h j) :
    (a.book U).mean (fun h => f h (e h)) ≤
      k.mean (fun i => miss (k.p i ≤ B)) + (if a.alpha = 1 then 0 else B / a.alpha) +
      2 * k.mean (fun i => (a.book U).mean (fun h => a.weight (h i) * f h i)) := by
  let w := fun h : U → Option (Fin m) => fun i =>
    if a.alpha = 1 then a.weight (h i) else if k.p i ≤ B then a.weight (h i) else 0
  have h₁ (h i) : 0 ≤ w h i := by unfold w; split_ifs <;> simp [nonneg]
  have h₂ (h i) : w h i ≤ a.weight (h i) := by unfold w; split_ifs <;> simp [nonneg]
  have h₃ (h) : f h (e h) ≤ (1-k.mean (w h))^2 +
      2 * k.mean (fun i => a.weight (h i) * f h i) := by
    refine (loss_min k (f h) _ (hf h) (hu h) (h₁ h) _ (he h)).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (k.mean_mono fun i => mul_le_mul_of_nonneg_right (h₂ h i) (hf h i)) (by norm_num))
  refine ((a.book U).mean_mono h₃).trans ?_
  rw [Law.mean_add,Law.mean_scale,Law.mean_comm (a.book U) k (fun h i => a.weight (h i) * f h i)]
  apply add_le_add _ le_rfl
  by_cases ha : a.alpha = 1
  · simp only [w,ha,↓reduceIte,add_zero]
    rw [a.full ha]
    exact (k.mean_const 0).symm.le.trans (k.mean_mono fun _ => miss_nn _)
  · simpa only [w,ha,↓reduceIte] using a.shortage k B hb

theorem select (p : Law Ω) (x : Ω → X) (k : X → Law U) (B : ℝ) (hb : 0 ≤ B)
    (f : (U → Option (Fin m)) → Ω → U → ℝ) (hf : ∀ h o i, 0 ≤ f h o i)
    (hu : ∀ h o i, f h o i ≤ 1) :
    ∃ (h : U → Option (Fin m)) (e : X → U),
    p.mean (fun o => f h o (e (x o))) ≤
      p.mean (fun o => (k (x o)).mean (fun i => miss ((k (x o)).p i ≤ B) +
        2 * (a.book U).mean (fun h => a.weight (h i) * f h o i))) +
        (if a.alpha = 1 then 0 else B / a.alpha) := by
  let _ : Nonempty Ω := ⟨p.some_pos.choose⟩
  let _ : Nonempty U := ⟨(k (x p.some_pos.choose)).some_pos.choose⟩
  let q := p.given id x
  let F := fun y h i => (q y).mean fun o => f h o i
  choose e _ he using fun h y => exists_min_image univ (F y h) univ_nonempty
  let Q := a.book U
  let price := fun h => p.mean (fun o => f h o (e h (x o)))
  obtain ⟨h,hh⟩ := Q.min_le price
  refine ⟨h,e h,hh.trans ?_⟩
  have hp (h) : price h = p.mean (fun o => F (x o) h (e h (x o))) :=
    (p.tower id x (fun y o => f h o (e h y))).symm
  rw [show price = _ from funext hp]
  rw [Law.mean_comm Q p (fun h o => F (x o) h (e h (x o)))]
  let t := fun y o => (k y).mean fun i => miss ((k y).p i ≤ B) +
    2 * Q.mean (fun h => a.weight (h i) * f h o i)
  change _ ≤ p.mean (fun o => t (x o) (id o)) + _
  rw [← p.tower id x t,← p.mean_const (if a.alpha = 1 then (0:ℝ) else B / a.alpha),← Law.mean_add]
  apply p.mean_mono
  intro o
  let y := x o
  have h₀ (h i) : 0 ≤ F y h i := ((q y).mean_const 0).symm.le.trans
    ((q y).mean_mono fun z => hf _ z _)
  have h₁ (h i) : F y h i ≤ 1 := (q y).mean_le fun z => hu _ z _
  refine (a.choose_action (k y) B hb (F y) h₀ h₁ (fun h => e h y)
    (fun h j => he h y j (mem_univ _))).trans_eq ?_
  have eq : (q y).mean (t y) =
      (k y).mean (fun i => miss ((k y).p i ≤ B)) +
      2 * (k y).mean (fun i => Q.mean (fun h => a.weight (h i) * F y h i)) := by
    unfold t
    rw [Law.mean_comm (q y) (k y) (fun o i => miss ((k y).p i ≤ B) +
      2 * Q.mean (fun h => a.weight (h i) * f h o i))]
    simp only [Law.mean_add,Law.mean_const,Law.mean_scale]
    congr 2
    apply Law.mean_congr
    intro i _
    rw [Law.mean_comm (q y) Q (fun o h => a.weight (h i) * f h o i)]
    simp only [Law.mean_scale,F]
  rw [add_right_comm]
  exact congrArg (· + _) eq.symm

end HB.Hash.Param
