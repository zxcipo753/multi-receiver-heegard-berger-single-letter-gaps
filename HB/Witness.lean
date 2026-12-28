module
public import HB.Relation
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Grid

open Converse

theorem pair_witness :
    ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (Q : Bool → Bool → E → Octet),
    Fintype.card (Bool × E) = 2^31 ∧ Fintype.card (Bool × Octet) = 512 ∧
    (∀ x (v : Bool → Bool × Octet), ∃ z, 0 < (perturbed (obs Q) (ans Q)).law.p z ∧
      (perturbed (obs Q) (ans Q)).x z = x ∧
      ∀ i, (perturbed (obs Q) (ans Q)).y i z = v i) ∧
    ∀ (d : Bool → ℝ), 0 ≤ d → (∀ i, d i ≤ 1/2^12) →
    let s := source (obs Q) (ans Q)
    let t := perturbed (obs Q) (ans Q)
    Rstar s d ≤ (15 : ℝ) ∧
    ((lg (6/5) : ℝ) : EReal) ≤ L s 0 - Rstar s 0 ∧
    ((23/100 : ℝ) : EReal) < L s d - Rstar s d ∧
    Rstar t (fun _ => 1/2^12) ≤ ((15+1/2^10 : ℝ) : EReal) ∧
    ((23/100 : ℝ) : EReal) < L t (fun _ => 1/2^12) - Rstar t (fun _ => 1/2^12) := by
  have size : Fintype.card Octet = 256 := by simp [Octet]
  obtain ⟨s,good⟩ := exact_relation false size
  have m : Fintype.card ↥s = 2^30 := (Fintype.card_coe _).trans good.1
  have e : Nonempty ↥s := Fintype.card_pos_iff.mp (by rw [m]; decide)
  refine ⟨↥s,inferInstance,e,pairQ s,by norm_num [m],by norm_num [size],
    support _ _,fun d hd hc => tagged_bounds _ m size
      (fun t => (tagged_relation s good t).1) (fun t => (tagged_relation s good t).2) d hd hc⟩

theorem binary_witness :
    ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (q : Bool → E → Octet) (r : E ≃ E),
    Fintype.card E = 2^30 ∧ Function.Involutive r ∧
    let s := reversed r (fun i : Bool × Fin 8 => fun z => q i.1 z i.2)
    let d := fun _ : Bool × Fin 8 => (1 : ℝ)/2^16
    Rstar s d ≤ ((15+1/2^10 : ℝ) : EReal) ∧
    ((1/100 : ℝ) : EReal) < L s d - Rstar s d := by
  have size : Fintype.card Octet = 256 := by simp [Octet]
  obtain ⟨s,good⟩ := exact_relation true size
  have m : Fintype.card ↥s = 2^30 := (Fintype.card_coe _).trans good.1
  have e : Nonempty ↥s := Fintype.card_pos_iff.mp (by rw [m]; decide)
  obtain ⟨inv,h,rho⟩ := binary_relation s good
  exact ⟨↥s,inferInstance,e,_,_,m,inv,binary_block _ _ inv m h rho⟩

end HB.Grid
