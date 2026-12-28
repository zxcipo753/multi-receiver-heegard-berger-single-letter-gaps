module
public import HB.Sequence
public import HB.TheoremFive

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Topology
namespace HB
open Sequence
variable {Ω X I J K U : Type} {Y A : I → Type}
  [Fintype Ω] [Fintype X] [Fintype K] [Fintype U]
  [Fintype I] [Fintype J] [LinearOrder J] [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)]
  (s : Problem I Ω X Y A)

theorem generator_achievable (l : Layers I X Y A K J U) (z : Point I)
    (hz : (listCost s l,errors s l.kernel l.decode) ≤ z) : z ∈ operationalRegion s := by
  let M := fun i => ∑ x, ∑ v, s.loss i x v
  have nn (i) : 0 ≤ M i := sum_nonneg fun _ _ => sum_nonneg fun _ _ => s.nonneg _ _ _
  have hb (i x v) : s.loss i x v ≤ M i :=
    (single_le_sum (fun a _ => s.nonneg i x a) (mem_univ v)).trans
      (single_le_sum (fun b _ => sum_nonneg fun a _ => s.nonneg i b a) (mem_univ x))
  let F := fun ε : ℝ => (z.1+ε,fun i => z.2 i + ε + M i * ε)
  have hc : Continuous F := by unfold F; fun_prop
  have eq : F 0 = z := by simp [F]
  rw [← eq]
  refine mem_closure_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto F (𝓝[>] 0) (𝓝 (F 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  obtain ⟨n,hn,p,rate,bad⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (empty_ready s l ε he ε ε he he)).exists
  let D := fun i => errors s l.kernel l.decode i + ε
  have hp : 0 ≤ D := by
    intro i
    have h : 0 ≤ errors s l.kernel l.decode i := by
      unfold errors
      rw [← (jointLaw s l.kernel).mean_const 0]
      exact Law.mean_mono _ fun _ => s.nonneg _ _ _
    exact add_nonneg h he.le
  refine ⟨_,⟨n,hn,finish l p,rfl⟩,rate.trans (add_le_add hz.1 le_rfl),fun i => ?_⟩
  exact (finish_loss s l p hn D hp i _ (hb i)).trans
    (add_le_add (add_le_add (hz.2 i) le_rfl) (mul_le_mul_of_nonneg_left bad (nn i)))

theorem list_achievable : region (listPoints s) ⊆ operationalRegion s := by
  apply closure_minimal _ isClosed_closure
  apply convexHull_min _ (Sharing.convex s)
  rintro z ⟨_,⟨K,J,U,ik,ij,lj,iu,l,rfl⟩,hz⟩
  exact generator_achievable s l z hz

theorem operational_le_list (d : I → ℝ) : Rstar s d ≤ L s d :=
  boundary_anti (list_achievable s) d

variable [Nonempty I]

theorem proposition_four :
    listPoints s ⊆ operationalRegion s ∧ ∀ d, Rstar s d ≤ L s d ∧ L s d ≤ C s d := by
  refine ⟨?_,fun d => ⟨operational_le_list s d,list_le_common s d⟩⟩
  rintro z ⟨K,J,U,ik,ij,lj,iu,l,rfl⟩
  exact generator_achievable s l _ le_rfl

theorem few_active (a : ∀ i, X → A i) (h : ∀ i, s.loss i = hamming (a i))
    (d : I → ℝ) (hd : ∀ i j, d i < 1 → d j < 1 → i = j) :
    C s d = L s d ∧ L s d = Rstar s d := by
  obtain ⟨i,hi⟩ : ∃ i, ∀ j, j ≠ i → 1 ≤ d j := by
    by_cases hh : ∃ i, d i < 1
    · obtain ⟨i,hi⟩ := hh
      exact ⟨i,fun j hj => le_of_not_gt fun t => hj (hd j i t hi)⟩
    · exact ⟨Classical.arbitrary I,fun j _ => le_of_not_gt fun t => hh ⟨j,t⟩⟩
  let fixed := fun j => a j (s.x s.law.some_pos.choose)
  have low := one_active s i fixed (by
    intro j _ x; rw [h]; unfold hamming; split <;> norm_num) d hi
  have high := operational_le_list s d
  have cmp := list_le_common s d
  exact ⟨le_antisymm (low.trans high) cmp,le_antisymm (cmp.trans low) high⟩

theorem constant_sides (d : I → ℝ) (h : ∀ i, Fintype.card (Y i) ≤ 1) :
    C s d = L s d ∧ L s d = Rstar s d := by
  have e : sideBudget Y = 0 := by
    apply sum_eq_zero
    intro i _
    let _ : Nonempty (Y i) := ⟨s.y i s.law.some_pos.choose⟩
    have hc := le_antisymm (h i) (Fintype.card_pos (α := Y i))
    simp [hc,lg]
  have low : C s d ≤ Rstar s d := by
    apply boundary_anti _ d
    intro z hz
    simpa [e] using closed_ceiling s z hz
  have high := operational_le_list s d
  have cmp := list_le_common s d
  exact ⟨le_antisymm (low.trans high) cmp,le_antisymm (cmp.trans low) high⟩

end HB
