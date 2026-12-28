module
public import HB.Select

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB.Hash.Param
variable {U X Ω I : Type} [Fintype U] [Fintype X] [Fintype Ω] [Fintype I] {m : ℕ}
  (a : Param m)
open Typical

def index (h : U → Option (Fin m)) (u : U) := (h u).getD ⟨0,a.size⟩

def read (h : U → Option (Fin m)) (q : Law U) (j : Fin m) :=
  let _ : Nonempty U := ⟨q.some_pos.choose⟩
  if e : ∃ v, h v = some j ∧ ∀ w, h w = some j → q.p w ≤ q.p v then e.choose
  else Classical.arbitrary U

theorem read_spec (h : U → Option (Fin m)) (q : Law U) (u : U) (v : Fin m)
    (hu : h u = some v) : h (read h q v) = h u ∧ q.p u ≤ q.p (read h q v) := by
  obtain ⟨w,hw,he⟩ := exists_max_image (univ.filter (fun z => h z = some v)) q.p
    ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have t : ∃ z, h z = some v ∧ ∀ y, h y = some v → q.p y ≤ q.p z :=
    ⟨w,(mem_filter.mp hw).2,fun y hy => he y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩
  simp only [read,dite_eq_left t]
  exact ⟨t.choose_spec.1.trans hu.symm,t.choose_spec.2 _ hu⟩

theorem packing (q : Law U) (u : U) (C : ℝ) (hc : 0 < C) :
    (a.book U).mean (fun h => a.weight (h u) * miss (read h q (a.index h u) = u)) ≤
      miss (C ≤ q.p u) + a.alpha / m / C := by
  by_cases ht : C ≤ q.p u
  · let T := univ.filter (fun w => w ≠ u ∧ C ≤ q.p w)
    have card : (T.card:ℝ) * C ≤ 1 := by
      rw [← nsmul_eq_mul,← sum_const]
      exact (sum_le_sum (fun w hw => (mem_filter.mp hw).2.2)).trans
        ((sum_le_univ_sum_of_nonneg q.nonneg).trans_eq q.total)
    have bound (h) : a.weight (h u) * miss (read h q (a.index h u) = u) ≤
        ∑ w ∈ T, a.weight (h u) * (if h w = h u then 1 else 0) := by
      have nn (w : U) (_ : w ∈ T) : 0 ≤ a.weight (h u) * (if h w = h u then 1 else 0) :=
        mul_nonneg (a.nonneg _) (by split <;> norm_num)
      cases hu : h u with
      | none => simp [weight]
      | some v =>
        have e : a.index h u = v := by simp [index,hu]
        rw [e]
        obtain ⟨hv,hq⟩ := read_spec h q u v hu
        by_cases he : read h q v = u
        · rw [← hu]
          simpa only [miss,he,↓reduceIte,mul_zero] using sum_nonneg nn
        · have t : read h q v ∈ T := mem_filter.mpr ⟨mem_univ _,he,ht.trans hq⟩
          simpa only [miss,he,hv,↓reduceIte,hu] using single_le_sum nn t
    refine ((a.book U).mean_mono bound).trans ?_
    have hm (f : U → (U → Option (Fin m)) → ℝ) :
        (a.book U).mean (fun h => ∑ w ∈ T, f w h) = ∑ w ∈ T, (a.book U).mean (f w) := by
      simp only [Law.mean,mul_sum]
      rw [sum_comm]
    rw [hm (fun w h => a.weight (h u) * (if h w = h u then 1 else 0))]
    rw [sum_congr rfl (g := fun _ => a.alpha / m)
      (fun w hw => a.collision u w (mem_filter.mp hw).2.1.symm),sum_const,nsmul_eq_mul]
    simp only [miss,ht,↓reduceIte,zero_add]
    rw [le_div_iff₀ hc,mul_right_comm]
    exact mul_le_of_le_one_left (div_nonneg a.pos.le (by positivity)) card
  · refine le_trans ?_ (le_add_of_nonneg_right (div_nonneg (div_nonneg a.pos.le (by positivity)) hc.le))
    rw [show miss (C ≤ q.p u) = 1 by simp [miss,ht],← a.moment u]
    apply Law.mean_mono
    intro h
    exact mul_le_of_le_one_right (a.nonneg _) (by unfold miss; split <;> norm_num)

end HB.Hash.Param

namespace HB.Hash.Param
variable {U X Ω I : Type} [Fintype U] [Fintype X] [Fintype Ω] [Fintype I] {m : ℕ}
  (a : Param m)
open Typical

omit [Fintype U] in
theorem miss_and (P : Prop) (Q : I → Prop) :
    miss (P ∧ ∀ i, Q i) ≤ miss P + ∑ i, miss (Q i) := by
  by_cases hp : P
  · by_cases h : ∀ i, Q i
    · exact (show miss (P ∧ ∀ i, Q i) = 0 by simp [miss,hp,h]).le.trans
        (add_nonneg (miss_nn _) (sum_nonneg fun _ _ => miss_nn _))
    · obtain ⟨i,hi⟩ := not_forall.mp h
      refine le_trans ?_ (le_add_of_nonneg_left (miss_nn P))
      refine le_trans ?_ (single_le_sum (fun j _ => miss_nn (Q j)) (mem_univ i))
      simp [miss,h,hi]
  · simp only [hp,false_and]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => miss_nn _)

theorem reliability (q : I → Law U) (u : U) (P : Prop) (C : ℝ) (hc : 0 < C) :
    (a.book U).mean (fun h => a.weight (h u) *
      miss (P ∧ ∀ i, read h (q i) (a.index h u) = u)) ≤
      miss P + ∑ i, (miss (C ≤ (q i).p u) + a.alpha / m / C) := by
  refine le_trans ((a.book U).mean_mono fun h => mul_le_mul_of_nonneg_left
    (miss_and P (fun i => read h (q i) (a.index h u) = u)) (a.nonneg (h u))) ?_
  simp only [mul_add,mul_sum,Law.mean_add,Law.mean_sum]
  apply add_le_add
  · simp_rw [mul_comm _ (miss P)]
    rw [Law.mean_scale,a.moment,mul_one]
  · exact sum_le_sum fun i _ => a.packing (q i) u C hc

theorem step (p : Law Ω) (x : Ω → X) (k : X → Law U) (q : I → Ω → Law U)
    (B C : ℝ) (hb : 0 ≤ B) (hc : 0 < C) (G : Ω → U → Prop) :
    ∃ (h : U → Option (Fin m)) (e : X → U),
    p.mean (fun o => miss (G o (e (x o)) ∧
      ∀ i, read h (q i o) (a.index h (e (x o))) = e (x o))) ≤
      p.mean (fun o => (k (x o)).mean (fun u => miss ((k (x o)).p u ≤ B) +
        2 * (miss (G o u) + ∑ i, (miss (C ≤ (q i o).p u) + a.alpha / m / C)))) +
        (if a.alpha = 1 then 0 else B / a.alpha) := by
  obtain ⟨h,e,he⟩ := a.select p x k B hb (fun h o u =>
    miss (G o u ∧ ∀ i, read h (q i o) (a.index h u) = u))
    (fun _ _ _ => miss_nn _) (by intros; unfold miss; split <;> norm_num)
  refine ⟨h,e,he.trans (add_le_add (p.mean_mono fun o => (k (x o)).mean_mono fun u => ?_) le_rfl)⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (a.reliability (fun i => q i o) u (G o u) C hc) (by norm_num))

end HB.Hash.Param
