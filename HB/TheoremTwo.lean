module
public import HB.Features
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Family
open Groups Function

open Converse
abbrev Bits := Bool × Fin 8

theorem theorem_two (k : ℕ) (hk : 16 ≤ k) :
    ∃ (n c : ℕ) (_ : NeZero n) (E : Type) (_ : Fintype E) (_ : Nonempty E)
      (q : Bool → E → Octet) (r : E ≃ E),
    let s := reversed r (fun i : Bits => fun z => q i.1 z i.2)
    let t := many s Unit id false n c
    let d := fun _ : Index Bits n c => (1 : ℝ)/2^16
    n = k/16 ∧ c = k%16 ∧ Fintype.card (Index Bits n c) = k ∧
    Fintype.card (Word E n × Unit) = 2^(30*(k/16)) ∧
    (∀ i : Index Bits n c, Fintype.card (side (Fin n × Bits) (Fin c) Bool Bool i) = 2) ∧
    hammingDemand t ∧ deterministic t ∧
    (((k/16:ℕ) * (1/100) : ℝ) : EReal) < L t d - Rstar t d := by
  obtain ⟨E,fe,ne,q,r,m,_,op,gap⟩ := Grid.binary_witness
  let n := k/16
  let c := k%16
  let : NeZero n := ⟨by unfold n; omega⟩
  refine ⟨n,c,inferInstance,E,fe,ne,q,r,?_⟩
  intro s t d
  refine ⟨rfl,rfl,?_,?_,?_,demand_many _ _ _ _ _ _ (fun i => ⟨_,rfl⟩),
    det_many _ _ _ _ _ _ (fun i => ⟨s.y i,fun _ => rfl⟩),?_⟩
  · simp [Index,Bits,n,c]
    omega
  · simpa only [Nat.add_zero] using size_many Unit n 30 0 m (by simp)
  · rintro (i|i) <;> exact Fintype.card_bool
  · have hd : 0 ≤ d := fun i => by norm_num [d]
    exact (strict_many s Unit id false d hd (15+1/2^10) (1/100)
      (fun _ => ⟨op,gap⟩)).2

end HB.Family
