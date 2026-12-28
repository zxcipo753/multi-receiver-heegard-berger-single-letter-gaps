module
public import HB.Assembly

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB.Groups

variable {I G X Ω R : Type} {Y A : I → Type} [Fintype Ω] [∀ i, Fintype (Y i)]
  [Fintype I] [Fintype G] [LinearOrder G] {s : Problem I Ω X Y A}
  {B : G → Type} [∀ g, Fintype (B g)] (parts : ∀ g, Group s (B g) R)
variable [Fintype X] [Fintype R] (e : Sigma B ≃ I)
  (he : ∀ g b, e ⟨g,b⟩ = (parts g).index b)
include he
open Assembly

theorem assembled (z : ∀ g, Point (B g))
    (h : ∀ g, z g ∈ upper (listPoints (parts g).problem)) :
    combine z e ∈ upper (listPoints s) := by
  choose v hv hle using h
  unfold listPoints at hv
  simp only [Set.mem_ofPred_eq] at hv
  choose K J U ik ij lj iu l hl using hv
  let _ : ∀ g, Fintype (K g) := ik
  let _ : ∀ g, Fintype (J g) := ij
  let _ : ∀ g, LinearOrder (J g) := lj
  let _ : ∀ g, Fintype (U g) := iu
  refine ⟨_,⟨(∀ g, K g),Lex (Sigma J),Sigma U,inferInstance,inferInstance,
    inferInstance,inferInstance,pack parts l e he,rfl⟩,?_,?_⟩
  · apply (cost parts l e he).trans
    exact sum_le_sum fun g _ => (congrArg Prod.fst (hl g)).le.trans (hle g).1
  · intro i
    obtain ⟨⟨g,b⟩,rfl⟩ := e.surjective i
    simp only [combine]
    rw [he,losses,show e.symm ((parts g).index b) = ⟨g,b⟩ by rw [← he,e.symm_apply_apply]]
    exact (congrArg (fun p => p.2 b) (hl g)).le.trans ((hle g).2 b)

theorem upper_region (z : ∀ g, Point (B g))
    (h : ∀ g, z g ∈ region (listPoints (parts g).problem)) :
    combine z e ∈ region (listPoints s) := by
  let F := fun t : ∀ g, Point (B g) => combine t e
  have hf : Continuous F := by
    unfold F combine
    apply Continuous.prodMk
    · fun_prop
    · apply continuous_pi; intro i; fun_prop
  let T := Set.univ.pi fun g => upper (listPoints (parts g).problem)
  have hz : z ∈ closure (convexHull ℝ T) := by
    unfold T
    rw [convexHull_pi,closure_pi_set]
    exact Set.mem_univ_pi.mpr h
  refine hf.closure_preimage_subset _ (closure_mono ?_ hz)
  apply convexHull_min
  · intro t ht
    exact subset_convexHull ℝ _ (assembled parts e he t (Set.mem_univ_pi.mp ht))
  · intro u hu v hv a b ha hb hab
    change F (a • u + b • v) ∈ convexHull ℝ (upper (listPoints s))
    have heq : F (a • u + b • v) = a • F u + b • F v := by
      apply Prod.ext
      · change ∑ g, (a * (u g).1 + b * (v g).1) =
          a * (∑ g, (u g).1) + b * (∑ g, (v g).1)
        rw [sum_add_distrib,mul_sum,mul_sum]
      · rfl
    rw [heq]
    exact (convex_convexHull ℝ _) hu hv ha hb hab


omit he in
theorem sum_infimum {T : G → Type} (f : ∀ g, T g → ℝ)
    (nn : ∀ g, 0 ≤ ⨅ x, (f g x : EReal)) (v : EReal)
    (h : ∀ z : ∀ g, T g, v ≤ ∑ g, (f g (z g) : EReal)) :
    v ≤ ∑ g, ⨅ x, (f g x : EReal) := by
  let m := fun g => ⨅ x, (f g x : EReal)
  by_cases ht : ∃ g, m g = ⊤
  · obtain ⟨g,hg⟩ := ht
    exact le_trans (le_top.trans_eq hg.symm) (single_le_sum (fun i _ => nn i) (mem_univ g))
  have ne (g) : Nonempty (T g) := by
    by_contra hn
    let _ : IsEmpty (T g) := not_nonempty_iff.mp hn
    exact ht ⟨g,by simp [m]⟩
  let w := fun (s : Finset G) (z : ∀ g, T g) g =>
    if g ∈ s then m g else (f g (z g) : EReal)
  have step (s : Finset G) (z : ∀ g, T g) : v ≤ ∑ g, w s z g := by
    induction s using Finset.induction_on generalizing z with
    | empty => simpa [w] using h z
    | @insert g s hg ih =>
      let c := ∑ i ∈ univ.erase g, w (insert g s) z i
      have hn : 0 ≤ c := by
        apply sum_nonneg
        intro i _
        unfold w
        split
        · exact nn i
        · exact (nn i).trans (iInf_le (fun x => (f i x : EReal)) _)
      rw [← add_sum_erase _ _ (mem_univ g),show w (insert g s) z g = m g by simp [w]]
      change v ≤ m g + c
      by_cases hc : c = ⊤
      · rw [hc,EReal.add_top_of_ne_bot (EReal.bot_lt_zero.trans_le (nn g)).ne']
        exact le_top
      have br := EReal.sub_le_iff_le_add (a := v) (b := c)
        (c := m g) (.inl (EReal.bot_lt_zero.trans_le hn).ne') (.inl hc)
      apply br.mp
      apply le_iInf
      intro x
      rw [EReal.sub_le_iff_le_add (.inl (EReal.bot_lt_zero.trans_le hn).ne') (.inl hc)]
      have t := ih (Function.update z g x)
      rw [← add_sum_erase _ _ (mem_univ g)] at t
      apply t.trans_eq
      apply congrArg₂ (· + ·)
      · simp [w,hg]
      · apply sum_congr rfl
        intro i hi
        simp [w,(mem_erase.mp hi).1]
  simpa [w,m] using step univ (fun g => (ne g).some)

theorem direct_upper (d : I → ℝ) :
    L s d ≤ ∑ g, L (parts g).problem (fun b => d ((parts g).index b)) := by
  let D := fun g b => d ((parts g).index b)
  let T := fun g => {r : ℝ // (r,D g) ∈ region (listPoints (parts g).problem)}
  refine sum_infimum (T := T) (fun _ r => r.val)
    (fun g => L_nonnegative (parts g).problem (D g)) (L s d) ?_
  intro z
  rw [← EReal.coe_finsetSum]
  have hz := upper_region parts e he (fun g => ((z g).val,D g)) (fun g => (z g).property)
  have eq : combine (fun g => ((z g).val,D g)) e = (∑ g, (z g).val,d) := by
    refine Prod.ext rfl ?_
    funext i
    change d ((parts (e.symm i).1).index (e.symm i).2) = d i
    rw [← he]
    exact congrArg d (e.apply_symm_apply _)
  rw [eq] at hz
  exact iInf_le_of_le (⟨_,hz⟩ : {r : ℝ // (r,d) ∈ region (listPoints s)}) le_rfl

theorem list_direct_sum [∀ g, Nonempty (B g)]
    (recover : ∀ o t, s.x o = s.x t ↔ ∀ g, (parts g).problem.x o = (parts g).problem.x t)
    (indep : H s.law s.x = ∑ g, H s.law (parts g).problem.x) (d : I → ℝ) :
    L s d = ∑ g, L (parts g).problem (fun b => d ((parts g).index b)) := by
  apply le_antisymm (direct_upper parts e he d)
  refine direct_lower parts ?_ recover indep d
  intro i
  obtain ⟨⟨g,b⟩,h⟩ := e.surjective i
  exact ⟨g,b,(he g b).symm.trans h⟩

end HB.Groups
