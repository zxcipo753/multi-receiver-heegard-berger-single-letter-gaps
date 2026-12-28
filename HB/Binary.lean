module
public import HB.Gaps
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Converse
abbrev Octet := Fin 8 → Bool
variable {E : Type} [Fintype E] [Nonempty E]

theorem binary_block (q : Bool → E → Octet) (r : E ≃ E) (hr : Function.Involutive r)
    (m : Fintype.card E = 2^30) (h : identifies q (fun i => q i ∘ r))
    (hn : rho (relation q (fun i => q i ∘ r)) ≤ 128 / (40/39)) :
    let s := reversed r (fun i : Bool × Fin 8 => fun z => q i.1 z i.2)
    let d := fun _ : Bool × Fin 8 => (1 : ℝ)/2^16
    Rstar s d ≤ ((15+1/2^10 : ℝ) : EReal) ∧
      ((1/100 : ℝ) : EReal) < L s d - Rstar s d := by
  intro s d
  let b := fun i j z => q i z j
  let a := fun i j z => q i (r z) j
  have op : Rstar s d ≤ ((15+1/2^10 : ℝ) : EReal) := by
    have hp : 0 < lengthN := by unfold lengthN; positivity
    have he : Even lengthN := ⟨2^63,by norm_num [lengthN]⟩
    obtain ⟨c,cc⟩ := reversed_block he r hr (fun i : Bool × Fin 8 => fun z => q i.1 z i.2)
    rw [m] at cc
    have ht : (15+1/2^10,d) ∈ operationalRegion s := by
      refine subset_closure ⟨_,⟨lengthN,hp,c,rfl⟩,cc.1.trans concrete_rate,fun i => ?_⟩
      exact (cc.2 i).trans ((le_add_of_nonneg_right (by unfold eta; positivity)).trans
        concrete_error.le)
    exact iInf_le_of_le (⟨_,ht⟩ : {u : ℝ // (u,d) ∈ operationalRegion s}) le_rfl
  have lb : ((15+1/2^10+1/100 : ℝ) : EReal) < L s d := by
    refine lt_of_lt_of_le ?_ (Split.merge_rate (uniform E) id b a d)
    refine lt_of_lt_of_le ?_ (lower q (fun i => q i ∘ r) (7-lg (40/39)) 32
      (fun p => (table_post _ _ h p).trans (log_table _ _ (by norm_num) hn)) (by norm_num) _)
    have lm : lg (Fintype.card E) = 30 := by rw [m,Nat.cast_pow,Nat.cast_ofNat,lg_pow]; norm_num
    have ly : lg (Fintype.card Octet) = 8 := by
      rw [show Fintype.card Octet = 2^8 by simp [Octet],Nat.cast_pow,Nat.cast_ofNat,lg_pow]
      norm_num
    rw [EReal.coe_lt_coe_iff,lm,ly,show Fintype.card Octet = 256 by simp [Octet]]
    have e : (∑ i, ∑ j, d (i,j)) = 16 / 2^16 := by norm_num [d]
    rw [e]
    linarith only [ratio_binary,small_penalty 256 (by norm_num) (by norm_num)]
  refine ⟨op,?_⟩
  rw [EReal.lt_sub_iff_add_lt (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))]
  refine lt_of_le_of_lt (add_le_add le_rfl op) ?_
  rw [add_comm,← EReal.coe_add]
  exact lb

end HB.Converse
