module
public import HB.LocalCode
public import HB.SmallGroups

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB.Groups
variable {I G X Ω R : Type} {Y A : I → Type} [Fintype Ω] [∀ i, Fintype (Y i)]
  [Fintype G] {s : Problem I Ω X Y A} {B : G → Type}
  (parts : ∀ g, Group s (B g) R)

def Allocated (z : Point I) := ∃ r : G → ℝ, (∀ g, 0 ≤ r g) ∧ (∑ g, r g) ≤ z.1 ∧
  ∀ g, (r g,fun b => z.2 ((parts g).index b)) ∈ operationalRegion (parts g).problem

theorem closed_allocation {z : Point I} (hz : z ∈ closure {p | Allocated parts p}) :
    ∃ r : G → ℝ, (∑ g, r g) ≤ z.1 ∧
      ∀ g, (r g,fun b => z.2 ((parts g).index b)) ∈ operationalRegion (parts g).problem := by
  let T := G → Set.Icc (0 : ℝ) (z.1 + 1)
  let S : Set (Point I × T) := {p | (∑ g, (p.2 g).val) ≤ p.1.1} ∩
    ⋂ g, {p | ((p.2 g).val,fun b => p.1.2 ((parts g).index b)) ∈
      operationalRegion (parts g).problem}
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
    exact ⟨(p,t),⟨hr,Set.mem_iInter.mpr (fun g => h g)⟩,rfl⟩
  obtain ⟨⟨p,t⟩,⟨hl,h⟩,e⟩ := hi
  change p = z at e
  subst p
  exact ⟨fun g => (t g).val,hl,fun g => Set.mem_iInter.mp h g⟩

variable [Fintype X] [Fintype R] [LinearOrder G] [∀ g, Fintype (B g)]
  (recover : ∀ o t, s.x o = s.x t ↔ ∀ g, (parts g).problem.x o = (parts g).problem.x t)
  (indep : H s.law s.x = ∑ g, H s.law (parts g).problem.x)
include recover indep

omit [∀ g, Fintype (B g)] in
theorem block_charge {b : ℕ} (c : Block I X Y A b) :
    (∑ g, (parts g).info c) ≤ (c.bits : ℝ) / b := by
  let p := s.law.iid b
  let x := fun w : Word Ω b => s.x ∘ w
  let v := fun g => (parts g).wordX (b := b)
  let z := Group.message s c
  have hx (u w) : x u = x w ↔ ∀ g, v g u = v g w := by
    simp only [x,v,Group.wordX,funext_iff,Function.comp_apply,recover]
    exact forall_comm
  have hp : H p x = ∑ g, H p (v g) := by
    unfold x v p Group.wordX
    simp only [iid_H,indep]
    exact sum_comm
  simp only [Group.info,← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Allocation.separate p x v z hx hp).trans ?_
  rw [Allocation.symmetry]
  refine (sub_le_self _ (cond_nn _ _ _)).trans ((entropy_cap p z).trans_eq ?_)
  rw [Fintype.card_fin,Nat.cast_pow,lg,Nat.cast_ofNat,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num),mul_one]

theorem allocate : achievable s ⊆ {z | Allocated parts z} := by
  rintro z ⟨_,⟨b,hb,c,rfl⟩,hz⟩
  refine ⟨fun g => (parts g).info c,fun g => ?_,(block_charge parts recover indep c).trans hz.1,
    fun g => (parts g).projected_code c hb _ (fun i => hz.2 _)⟩
  exact div_nonneg (sub_nonneg.mpr (cond_top _ _ _)) (by positivity)

theorem operational_lower (d : I → ℝ) :
    (∑ g, Rstar (parts g).problem (fun b => d ((parts g).index b))) ≤ Rstar s d := by
  apply le_iInf
  intro r
  obtain ⟨u,hu,h⟩ := closed_allocation parts (z := (r.val,d))
    (closure_mono (allocate parts recover indep) r.property)
  refine le_trans ?_ (EReal.coe_le_coe_iff.mpr hu)
  rw [EReal.coe_finsetSum]
  apply sum_le_sum
  intro g _
  exact iInf_le_of_le (⟨u g,h g⟩ :
    {v : ℝ // (v,fun b => d ((parts g).index b)) ∈ operationalRegion (parts g).problem}) le_rfl

theorem operational_sum (e : Sigma B ≃ I) (he : ∀ g b, e ⟨g,b⟩ = (parts g).index b)
    (d : I → ℝ) : Rstar s d = ∑ g, Rstar (parts g).problem (fun b => d ((parts g).index b)) :=
  le_antisymm (operational_upper parts e he d) (operational_lower parts recover indep d)

end HB.Groups
