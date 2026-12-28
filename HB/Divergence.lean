module
public import HB.Rename
public import HB.ThreeWays
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Family
open Groups Function

open Sparse Grid Converse

theorem large_pair (t : ℕ) (ht : 1 ≤ t) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Nonempty Y)
      (s : Problem Bool X X (fun _ => Y) (fun _ => Y)),
    Fintype.card Y = 2^(16*t+1) ∧ hammingDemand s ∧
    ∀ d : Bool → ℝ, 0 ≤ d → (∀ i, d i < 1) →
      Rstar s d ≤ ((baseline t d - t*saving d : ℝ):EReal) ∧
      ((t*saving d - 7:ℝ):EReal) ≤ L s d - Rstar s d := by
  let N := Fin (2^(16*t))
  have size : Fintype.card N = 2^(16*t) := Fintype.card_fin _
  obtain ⟨s,m,norms⟩ := family_relation t ht size
  have ne : Nonempty ↥s := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe,m]; positivity)
  have ce := (Fintype.card_coe s).trans m
  let Q := pairQ s
  have ident (b : Bool) : identifies (orient Q b) (orient Q (!b)) := by
    intro z w h
    exact Subtype.ext (((records s b z).symm.trans (congrArg (turn b) h)).trans (records s b w))
  refine ⟨Bool × ↥s,Bool × N,inferInstance,inferInstance,inferInstance,source (obs Q) (ans Q),
    by rw [Fintype.card_prod,Fintype.card_bool,size,pow_succ,mul_comm],
    fun i => ⟨ans Q i,rfl⟩,fun d hd h => ?_⟩
  have op := three_ways Q t size ce d hd h
  refine ⟨op,le_trans ?_ (EReal.sub_le_sub (price Q t size ce ident norms d) op)⟩
  rw [← EReal.coe_sub,EReal.coe_le_coe_iff]
  linarith

def witness {I : Type} [Fintype I] (d : I → ℝ) (B M : ℝ) :=
  ∃ (Ω X A : Type) (Y : I → Type) (_ : Fintype Ω) (_ : Fintype X) (_ : Fintype A)
    (_ : ∀ i, Fintype (Y i)) (s : Problem I Ω X Y (fun _ => A)),
    hammingDemand s ∧ (∀ i, (Fintype.card (Y i):ℝ) ≤ B) ∧
    Rstar s d < ⊤ ∧ (M:EReal) < L s d - Rstar s d

theorem unbounded {I : Type} [Fintype I] (d : I → ℝ) (hd : 0 ≤ d)
    (i j : I) (ne : i ≠ j) (hi : d i < 1) (hj : d j < 1)
    (M : ℝ) : ∃ B, witness d B M := by
  let f := fun b : Bool => if b then j else i
  have inj : Injective f := by
    intro a b; cases a <;> cases b <;> simp [f,ne,ne.symm]
  let E := {x : I // x ∉ Set.range f}
  let e : Bool ⊕ E ≃ I :=
    (Equiv.sumCongr (Equiv.ofInjective f inj) (Equiv.refl _)).trans (Equiv.sumCompl _)
  let a := d ∘ f
  have ha : 0 ≤ a := fun b => hd _
  have hs : 0 < saving a := sub_pos.mpr (max_lt hi hj)
  obtain ⟨t,h⟩ := exists_nat_gt (max 0 ((M+7)/saving a))
  obtain ⟨hp,hg⟩ := max_lt_iff.mp h
  have ht : 0 < t := by exact_mod_cast hp
  obtain ⟨X,Y,fx,fy,ny,s,sz,dem,H⟩ := large_pair t ht
  obtain ⟨op,gap⟩ := H a ha (by intro b; cases b; exact hi; exact hj)
  let v := Classical.arbitrary Y
  let u := pad s E Unit false id v
  have hL : L s a ≤ L u (d ∘ e) := pad_list s E Unit false id v (d ∘ e)
  have hR : Rstar u (d ∘ e) ≤ Rstar s a :=
    pad_rate s E Unit false id v (d ∘ e) (fun _ => hd _)
  have hh : hammingDemand u := by
    rintro (b|r)
    · obtain ⟨g,eq⟩ := dem b
      exact ⟨fun x => g x.1,funext fun x => congrFun eq x.1⟩
    · exact ⟨fun _ => v,rfl⟩
  have r := rename_code u e.symm (d ∘ e)
  rw [show (d ∘ e) ∘ e.symm = d by funext x; simp] at r
  refine ⟨(Fintype.card Y:ℝ),X × Unit,X × Unit,Y,_,inferInstance,inferInstance,fy,
    (fun x => sideFinite E (e.symm x)),rename u e.symm,renameDemand u e.symm hh,?_,
    (r.trans (hR.trans op)).trans_lt (EReal.coe_lt_top _),?_⟩
  · intro x
    change (Fintype.card (side Bool E Y Y (e.symm x)) : ℝ) ≤ _
    cases e.symm x <;> exact le_rfl
  · refine lt_of_lt_of_le ?_ (rename_gap u e.symm d)
    refine lt_of_lt_of_le ?_ (gap.trans (EReal.sub_le_sub hL hR))
    exact EReal.coe_lt_coe_iff.mpr (by linarith only [(div_lt_iff₀ hs).mp hg])

end HB.Family
