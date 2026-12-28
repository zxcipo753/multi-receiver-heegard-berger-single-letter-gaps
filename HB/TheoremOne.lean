module
public import HB.Features
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Family
open Groups Function

open Converse
abbrev Letter := Bool × Octet
abbrev Extra (c : ℕ) := Fin c → Bool

def bounds {Ω X A : Type} [Fintype Ω] {n c : ℕ} [NeZero n]
    {Y : Index Bool n c → Type}
    (s : Problem (Index Bool n c) Ω X Y (fun _ => A)) (d : Index Bool n c → ℝ) :=
  Rstar s d ≤ ((n*(((15 : ℕ) : ℝ)+1/((2 : ℕ) : ℝ)^10)+c : ℝ) : EReal) ∧
  L s d - Rstar s d ≤ C s d - Rstar s d ∧
  ((n*(((23 : ℕ) : ℝ)/((100 : ℕ) : ℝ)) : ℝ) : EReal) < L s d - Rstar s d

theorem assemble_bounds {Ω X : Type} [Fintype Ω] [Fintype X]
    (s : Problem Bool Ω X (fun _ => Letter) (fun _ => Letter))
    {n c : ℕ} [NeZero n] (d : Index Bool n c → ℝ) (hd : 0 ≤ d)
    (h : ∀ g, Rstar s (slice d g) ≤ ((15+1/2^10 : ℝ) : EReal) ∧
      ((23/100:ℝ):EReal) < L s (slice d g) - Rstar s (slice d g)) :
    bounds (many s (Extra c) (fun _ => ()) (false,fun _ => false) n c) d := by
  obtain ⟨r,l⟩ := strict_many s (Extra c) (fun _ => ()) (false,fun _ => false)
    d hd (15+1/2^10) (23/100) h
  exact ⟨r.trans (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right (by positivity))),
    EReal.sub_le_sub (list_le_common _ _) le_rfl,l⟩

theorem theorem_one (k : ℕ) (hk : 2 ≤ k) :
    ∃ (n c : ℕ) (_ : NeZero n) (E : Type) (_ : Fintype E) (_ : Nonempty E)
      (Q : Bool → Bool → E → Octet),
    let s := source (obs Q) (ans Q)
    let t := perturbed (obs Q) (ans Q)
    let u := many s (Extra c) (fun _ => ()) (false,fun _ => false) n c
    let w := many t (Extra c) (fun _ => ()) (false,fun _ => false) n c
    n = k/2 ∧ c = k - 2*n ∧ Fintype.card (Index Bool n c) = k ∧
    Fintype.card (Word (Bool × E) n × Extra c) = 2^(31*n+c) ∧
    (∀ i : Index Bool n c, Fintype.card (side (Fin n × Bool) (Fin c) Letter Unit i) ≤ 512) ∧
    hammingDemand u ∧ deterministic u ∧ hammingDemand w ∧ full w ∧
    (∀ d : Index Bool n c → ℝ, 0 ≤ d → (∀ i, d i ≤ 1/2^12) → bounds u d) ∧
    ((n*lg (6/5) : ℝ) : EReal) ≤ L u 0 - Rstar u 0 ∧
    bounds w (fun _ => 1/2^12) := by
  obtain ⟨E,fe,ne,Q,m,size,supp,h⟩ := Grid.pair_witness
  let n := k/2
  let c := k - 2*n
  let : NeZero n := ⟨by unfold n; omega⟩
  refine ⟨n,c,inferInstance,E,fe,ne,Q,?_⟩
  intro s t u w
  have b := h 0 le_rfl (fun _ => by norm_num)
  refine ⟨rfl,rfl,?_,size_many _ n 31 c m (by simp [Extra]),?_,
    demand_many _ _ _ _ _ _ (fun i => ⟨ans Q i,rfl⟩),
    det_many _ _ _ _ _ _ (fun i => ⟨obs Q i,fun _ => rfl⟩),
    demand_many _ _ _ _ _ _ (fun i => ⟨ans Q i,rfl⟩),
    full_many t _ _ _ _ supp,?_,?_,?_⟩
  · simp [Index,n,c]
    omega
  · rintro (i|i)
    · exact size.le
    · exact (show Fintype.card Unit ≤ 512 by simp)
  · intro d hd hc
    apply assemble_bounds s d hd
    intro g
    have e := h (slice d g) (fun _ => hd _) (fun _ => hc _)
    exact ⟨e.1.trans (EReal.coe_le_coe_iff.mpr (by norm_num)),e.2.2.1⟩
  · have a := lower_many s (Extra c) (fun _ => ()) (false,fun _ => false)
      (0 : Index Bool n c → ℝ) le_rfl 15 (fun _ => b.1) (fun _ => lg (6/5)) (fun _ => b.2.1)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using a
  · exact assemble_bounds t _ (fun _ => by norm_num) (fun _ => b.2.2.2)

end HB.Family
