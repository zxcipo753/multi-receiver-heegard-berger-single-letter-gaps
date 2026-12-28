module
public import HB.Copies
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Family
open Groups Function

variable {Ω I X Y A Z K J U : Type} [Fintype Ω] [Fintype X] [fy : Fintype Y]
  (s : Problem I Ω X (fun _ => Y) (fun _ => A)) (E F : Type) [Fintype F] [Nonempty F]
  (i₀ : I) (copy : Y → Z) (v : A)

def side (I E Y Z : Type) : I ⊕ E → Type := Sum.elim (fun _ => Y) (fun _ => Z)

instance sideFinite [fz : Fintype Z] (i : I ⊕ E) : Fintype (side I E Y Z i) :=
  Sum.rec (motive := fun j => Fintype (side I E Y Z j)) (fun _ => fy) (fun _ => fz) i

def pad : Problem (I ⊕ E) (Ω × F) (X × F) (side I E Y Z) (fun _ => A) where
  law := s.law.extend (fun _ => uniform F)
  x z := (s.x z.1,z.2)
  y := fun i z => match i with
    | .inl j => s.y j z.1
    | .inr _ => copy (s.y i₀ z.1)
  loss := Sum.elim (fun j x => s.loss j x.1) (fun _ => hamming (fun _ => v))
  nonneg := fun i x a => match i with
    | .inl j => s.nonneg j x.1 a
    | .inr _ => hamming_nonneg (fun _ : X × F => v) x a

variable [LinearOrder J] [Fintype I] [Fintype E] [Fintype K]
  (l : Layers (I ⊕ E) (X × F) (side I E Y Z) (fun _ => A) K J U)

def collect (i : I) := l.recv (.inl i) ∪ (univ.filter fun _ : E => i = i₀).biUnion (fun e : E => l.recv (.inr e))

def strip (i₀ : I) (l : Layers (I ⊕ E) (X × F) (side I E Y Z) (fun _ => A) K J U) : Layers I X (fun _ => Y) (fun _ => A) K J U where
  kernel x := ((uniform F).extend (fun r => l.kernel (x,r))).push Prod.snd
  u := l.u
  recv := collect E F i₀ l
  live j := by
    obtain ⟨i,h⟩ := l.live j
    cases i with
    | inl i => exact ⟨i,mem_union_left _ h⟩
    | inr e => exact ⟨i₀,mem_union_right _ (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,rfl⟩,h⟩)⟩
  decode i := l.decode (.inl i)
  localRule := fun i a b h => l.localRule (.inl i) a b ((view_eq _ _ _ _).mpr fun j hj =>
    (view_eq _ _ _ _).mp h j (mem_union_left _ hj))

omit [Fintype X] [Fintype Y] in
theorem strip_mean (f : Ω → K → ℝ) :
    (jointLaw s (strip E F i₀ l).kernel).mean (fun z => f z.1 z.2) =
    (jointLaw (pad s E F i₀ copy v) l.kernel).mean (fun z => f z.1.1 z.2) := by
  simp only [jointLaw,strip,pad,extend_mean,Function.comp_apply,Law.push_mean]

variable [Fintype Z] [Fintype U] [Fintype J]

theorem strip_cost :
    listCost s (strip E F i₀ l) ≤ listCost (pad s E F i₀ copy v) l := by
  let t := pad s E F i₀ copy v
  let q := jointLaw t l.kernel
  apply sub_le_sub
  · refine sum_le_sum fun j _ => ?_
    apply Layers.charge_le
    intro i hi
    let r := past (collect E F i₀ l i) j
    have e : term s (strip E F i₀ l) j i =
        cond q (l.u j ∘ Prod.snd) (fun z => (view l.u r z.2,s.y i z.1.1)) :=
      Law.same_cond _ _ _ _ _ _ (fun f => strip_mean s E F i₀ copy v l
        (fun o k => f (l.u j k) (view l.u r k,s.y i o)))
    rw [e]
    rcases mem_union.mp hi with hj|hj
    · refine le_trans ?_ (l.le_charge t j (.inl i) hj)
      apply refine_cond
      intro a b h
      refine Prod.ext ((view_eq _ _ _ _).mpr ?_) (Prod.mk.inj h).2
      intro k hk
      obtain ⟨hk,lt⟩ := mem_filter.mp hk
      exact (view_eq _ _ _ _).mp (Prod.mk.inj h).1 k (mem_filter.mpr ⟨mem_union_left _ hk,lt⟩)
    · obtain ⟨a,ha₀,ha⟩ := mem_biUnion.mp hj
      have hi₀ := (mem_filter.mp ha₀).2
      subst i
      refine le_trans ?_ (l.le_charge t j (.inr a) ha)
      apply refine_cond
      intro b c h
      refine Prod.ext ((view_eq _ _ _ _).mpr ?_) (congrArg copy (Prod.mk.inj h).2)
      intro k hk
      obtain ⟨hk,lt⟩ := mem_filter.mp hk
      exact (view_eq _ _ _ _).mp (Prod.mk.inj h).1 k (mem_filter.mpr
        ⟨mem_union_right _ (mem_biUnion.mpr ⟨a,ha₀,hk⟩),lt⟩)
  · refine (less_info q (view l.u univ ∘ Prod.snd) (t.x ∘ Prod.fst) Prod.fst).trans_eq ?_
    exact (Law.same_cond _ _ _ _ _ _ (fun f => strip_mean s E F i₀ copy v l
      (fun o k => f (view l.u univ k) (s.x o)))).symm

end HB.Family
