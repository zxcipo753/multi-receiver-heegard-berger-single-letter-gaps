module
public import HB.Projection

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB

variable {I Ω X J U K : Type} {Y A : I → Type} [Fintype Ω] [Fintype X] [∀ i, Fintype (Y i)]
  [Fintype I] [Fintype K] [Fintype J] [LinearOrder J] [Fintype U]
  (s : Problem I Ω X Y A) (l : Layers I X Y A K J U)

theorem layer_nonnegative (j : J) :
    cond (jointLaw s l.kernel) (l.u j ∘ Prod.snd)
      (fun z => (l.readAt (past univ j) z,s.x z.1)) ≤ charge s l j := by
  obtain ⟨i,hi⟩ := l.live j
  have e := markov s.law s.x (s.y i) l.kernel (l.u j) (view l.u (past univ j))
  let q := jointLaw s l.kernel
  let v := fun z : Ω × K => (l.readAt (past univ j) z,s.y i z.1)
  have hc : 0 ≤ cmi q (s.x ∘ Prod.fst) (l.u j ∘ Prod.snd) v :=
    sub_nonneg.mpr (less_info q (s.x ∘ Prod.fst) (fun z => (l.u j z.2,v z)) Prod.snd)
  have h : cond q (l.u j ∘ Prod.snd) (fun z => (l.readAt (past univ j) z,s.x z.1)) ≤
      cond q (l.u j ∘ Prod.snd) v := sub_nonneg.mp (hc.trans_eq e)
  refine h.trans (le_trans ?_ (l.le_charge s j i hi))
  apply refine_cond
  intro o t
  simp only [v,Prod.mk.injEq,Layers.read_eq,view_eq,past,mem_filter,mem_univ,true_and]
  exact fun h => ⟨fun b hb => h.1 b hb.2,h.2⟩

theorem list_nonnegative : 0 ≤ listCost s l := by
  apply sub_nonneg.mpr
  exact (chain (jointLaw s l.kernel) (fun j => l.u j ∘ Prod.snd) univ
    (s.x ∘ Prod.fst)).le.trans (sum_le_sum fun j _ => layer_nonnegative s l j)

theorem L_nonnegative (d : I → ℝ) : 0 ≤ L s d := by
  have h : region (listPoints s) ⊆ {z : Point I | 0 ≤ z.1} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_fst)
    apply convexHull_min
    · rintro z ⟨_,⟨K,J,U,ik,ij,lj,iu,a,rfl⟩,hz⟩
      exact (list_nonnegative s a).trans hz.1
    · intro u hu v hv a b ha hb _
      exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  apply le_iInf
  intro r
  exact EReal.coe_nonneg.mpr (h r.property)

namespace Groups
variable {G R : Type} [Fintype G] [LinearOrder G] {B : G → Type} [∀ g, Fintype (B g)]
  [∀ g, Nonempty (B g)] [Fintype R] {s : Problem I Ω X Y A}
  (parts : ∀ g, Group s (B g) R)

def Splits (z : Point I) := ∃ r : G → ℝ, (∀ g, 0 ≤ r g) ∧ (∑ g, r g) ≤ z.1 ∧
  ∀ g, (r g,fun b => z.2 ((parts g).index b)) ∈
    convexHull ℝ (upper (listPoints (parts g).problem))

omit [Fintype I] [Fintype X] [Fintype R] [LinearOrder G] [∀ g, Nonempty (B g)] in
theorem split_convex : Convex ℝ {z | Splits parts z} := by
  rintro u ⟨r,hr,hr',hu⟩ v ⟨t,ht,ht',hv⟩ a b ha hb he
  refine ⟨fun g => a * r g + b * t g,
    fun g => add_nonneg (mul_nonneg ha (hr g)) (mul_nonneg hb (ht g)),?_,?_⟩
  · rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left hr' ha) (mul_le_mul_of_nonneg_left ht' hb)
  · intro g
    exact (convex_convexHull ℝ _) (hu g) (hv g) ha hb he

omit [Fintype X] in
theorem splits (cover : ∀ i, ∃ g b, (parts g).index b = i)
    (recover : ∀ o t, s.x o = s.x t ↔ ∀ g, (parts g).problem.x o = (parts g).problem.x t)
    (indep : H s.law s.x = ∑ g, H s.law (parts g).problem.x) :
    convexHull ℝ (upper (listPoints s)) ⊆ {z | Splits parts z} := by
  apply convexHull_min _ (split_convex parts)
  rintro z ⟨u,hu,huz⟩
  obtain ⟨r,hr,h⟩ := direct_projection parts cover recover indep u hu
  refine ⟨r,?_,hr.trans huz.1,?_⟩
  · intro g
    obtain ⟨K,J,U,ik,ij,lj,iu,a,e⟩ := h g
    have eq := congrArg Prod.fst e
    exact (list_nonnegative (parts g).problem a).trans_eq eq
  · intro g
    exact subset_convexHull ℝ _ ⟨_,h g,le_rfl,fun b => huz.2 _⟩

omit [Fintype I] [Fintype X] [Fintype R] [LinearOrder G] [∀ g, Nonempty (B g)] in
theorem closed_splits {z : Point I} (hz : z ∈ closure {p | Splits parts p}) :
    ∃ r : G → ℝ, (∑ g, r g) ≤ z.1 ∧
      ∀ g, (r g,fun b => z.2 ((parts g).index b)) ∈ region (listPoints (parts g).problem) := by
  let T := G → Set.Icc (0 : ℝ) (z.1 + 1)
  let S : Set (Point I × T) := {p | (∑ g, (p.2 g).val) ≤ p.1.1} ∩
    ⋂ g, {p | ((p.2 g).val,fun b => p.1.2 ((parts g).index b)) ∈
      region (listPoints (parts g).problem)}
  have hS : IsClosed S := by
    apply IsClosed.inter
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · apply isClosed_iInter
      intro g
      let f := fun p : Point I × T => ((p.2 g).val,fun b => p.1.2 ((parts g).index b))
      exact IsClosed.preimage (show Continuous f by unfold f; fun_prop) isClosed_closure
  have hopen : IsOpen {p : Point I | p.1 < z.1 + 1} :=
    isOpen_lt continuous_fst continuous_const
  have hi : z ∈ Prod.fst '' S := by
    refine closure_minimal ?_ (isClosedMap_fst_of_compactSpace S hS)
      (hopen.inter_closure ⟨lt_add_one z.1,hz⟩)
    rintro p ⟨hp,r,hn,hr,h⟩
    let t : T := fun g => ⟨r g,hn g,(single_le_sum (fun i _ => hn i) (mem_univ g)).trans
      (hr.trans (le_of_lt hp))⟩
    exact ⟨(p,t),⟨hr,Set.mem_iInter.mpr (fun g => subset_closure (h g))⟩,rfl⟩
  obtain ⟨⟨p,t⟩,⟨hl,h⟩,e⟩ := hi
  change p = z at e
  subst p
  exact ⟨fun g => (t g).val,hl,fun g => Set.mem_iInter.mp h g⟩

omit [Fintype X] in
theorem direct_lower (cover : ∀ i, ∃ g b, (parts g).index b = i)
    (recover : ∀ o t, s.x o = s.x t ↔ ∀ g, (parts g).problem.x o = (parts g).problem.x t)
    (indep : H s.law s.x = ∑ g, H s.law (parts g).problem.x) (d : I → ℝ) :
    (∑ g, L (parts g).problem (fun b => d ((parts g).index b))) ≤ L s d := by
  apply le_iInf
  intro r
  obtain ⟨u,hu,h⟩ := closed_splits parts (z := (r.val,d))
    (closure_mono (splits parts cover recover indep) r.property)
  have e (t : Finset G) : ∑ g ∈ t, (u g : EReal) = ((∑ g ∈ t, u g : ℝ) : EReal) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih => rw [sum_insert ha,sum_insert ha,ih,EReal.coe_add]
  refine le_trans ?_ ((e univ).le.trans (EReal.coe_le_coe_iff.mpr hu))
  apply sum_le_sum
  intro g _
  exact iInf_le_of_le (⟨u g,h g⟩ :
    {v : ℝ // (v,fun b => d ((parts g).index b)) ∈ region (listPoints (parts g).problem)}) le_rfl

end Groups
end HB
