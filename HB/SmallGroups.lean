module
public import HB.Direct

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB
variable {I Ω X J U K : Type} {Y A : I → Type} [Fintype Ω] [Fintype X]
  [∀ i, Fintype (Y i)] [Fintype I] [Nonempty I]
  (s : Problem I Ω X Y A)

theorem small_group (h : Fintype.card I ≤ 2) (d : I → ℝ) : L s d = C s d := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card Bool by simpa using h)
  let f := Function.invFun e
  have hf (i) : f (e i) = i := Function.leftInverse_invFun e.injective i
  let t : Problem Bool Ω X (fun b => Y (f b)) (fun b => A (f b)) :=
    ⟨s.law,s.x,fun b => s.y (f b),fun b => s.loss (f b),fun b => s.nonneg (f b)⟩
  apply le_antisymm (list_le_common s d)
  apply boundary_anti
  apply region_mono
  rintro _ ⟨K,J,U,ik,ij,lj,iu,l,rfl⟩
  let a : Layers Bool X (fun b => Y (f b)) (fun b => A (f b)) K J U :=
    ⟨l.kernel,l.u,fun b => l.recv (f b),by
      intro j
      obtain ⟨i,hi⟩ := l.live j
      exact ⟨e i,by simpa [hf] using hi⟩,
      fun b => l.decode (f b),fun b => l.localRule (f b)⟩
  let m := Pair.bundle a
  let c : Common I X Y A K (↥(Pair.shared a) → U) (J → Option U) :=
    ⟨l.kernel,m.w,fun i => m.priv (e i),l.decode,by
      intro i u v hw hp
      have ht : l.decode (f (e i)) u = l.decode (f (e i)) v :=
        m.localRule (e i) u v hw hp
      rwa [hf] at ht⟩
  refine ⟨_,⟨_,_,_,ik,inferInstance,inferInstance,c,rfl⟩,?_,le_rfl⟩
  change commonCost s c ≤ listCost s l
  refine le_trans ?_ ((Pair.collapse t a).trans ?_)
  · let q := jointLaw s l.kernel
    let x := s.x ∘ (@Prod.fst Ω K)
    let w := m.w ∘ (@Prod.snd Ω K)
    let u := fun i => cmi q x w (s.y i ∘ Prod.fst)
    let v := fun b => cmi q x (m.priv b ∘ Prod.snd) (fun z => (w z,s.y (f b) z.1))
    have hv (b) : 0 ≤ v b := by
      let y := fun z : Ω × K => (w z,s.y (f b) z.1)
      exact sub_nonneg.mpr (less_info q x (fun z => (m.priv b z.2,y z)) Prod.snd)
    change univ.sup' univ_nonempty u +
      (∑ i, cmi q x (m.priv (e i) ∘ Prod.snd) (fun z => (w z,s.y i z.1))) ≤
      univ.sup' univ_nonempty (fun b => u (f b)) + ∑ b, v b
    apply add_le_add
    · apply sup'_le
      intro i _
      simpa only [hf] using le_sup' (fun b => u (f b)) (mem_univ (e i))
    · apply le_trans _ (sum_le_sum_of_subset_of_nonneg
        (subset_univ (univ.image e)) (fun b _ _ => hv b))
      rw [sum_image e.injective.injOn]
      apply le_of_eq
      apply sum_congr rfl
      intro i _
      exact congrArg (fun j => cmi q x (m.priv (e i) ∘ Prod.snd)
        (fun z => (w z,s.y j z.1))) (hf i).symm
  · apply sub_le_sub _ le_rfl
    apply sum_le_sum
    intro j _
    exact a.charge_le t _ _ fun b hb => l.le_charge s j (f b) hb

end HB
namespace HB.Groups
variable {I G X Ω R : Type} {Y A : I → Type} [Fintype Ω] [∀ i, Fintype (Y i)]
  [Fintype I] [Fintype G] [LinearOrder G] {s : Problem I Ω X Y A}
  {B : G → Type} [∀ g, Fintype (B g)] (parts : ∀ g, Group s (B g) R)
variable [Fintype X] [Fintype R] [∀ g, Nonempty (B g)]

theorem direct_sum (e : Sigma B ≃ I) (he : ∀ g b, e ⟨g,b⟩ = (parts g).index b)
    (recover : ∀ o t, s.x o = s.x t ↔ ∀ g, (parts g).problem.x o = (parts g).problem.x t)
    (indep : H s.law s.x = ∑ g, H s.law (parts g).problem.x)
    (size : ∀ g, Fintype.card (B g) ≤ 2) (d : I → ℝ) :
    L s d = ∑ g, C (parts g).problem (fun b => d ((parts g).index b)) := by
  rw [list_direct_sum parts e he recover indep]
  exact sum_congr rfl fun g _ => small_group _ (size g) _

end HB.Groups
