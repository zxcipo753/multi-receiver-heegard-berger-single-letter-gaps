module
public import HB.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology Classical
namespace HB

variable {Ω X Y Z A B W U V : Type} [Fintype Ω]

def hamming (f : X → A) (x : X) (a : A) : ℝ := if f x = a then 0 else 1

theorem hamming_nonneg (f : X → A) (x : X) (a : A) : 0 ≤ hamming f x a := by
  unfold hamming
  split <;> norm_num

theorem hamming_family_nonneg {I : Type} (g : I → X → A) :
    ∀ i x a, 0 ≤ hamming (g i) x a :=
  fun i => hamming_nonneg (g i)

theorem Law.iid_total (p : Law Ω) (n : ℕ) : (∑ w : Fin n → Ω, ∏ i, p.p (w i)) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Ω) (fun _ x => p.p x)]
  simp [p.total]

def Law.iid (p : Law Ω) (n : ℕ) : Law (Fin n → Ω) :=
  ⟨fun w => ∏ i, p.p (w i), fun w => prod_nonneg fun i _ => p.nonneg (w i), p.iid_total n⟩

theorem Law.extend_total (p : Law Ω) [Fintype V] (k : Ω → Law V) :
    (∑ w : Ω × V, p.p w.1 * (k w.1).p w.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp [← Finset.mul_sum, Law.total]

def Law.extend (p : Law Ω) [Fintype V] (k : Ω → Law V) : Law (Ω × V) :=
  ⟨fun w => p.p w.1 * (k w.1).p w.2, fun w => mul_nonneg (p.nonneg w.1) ((k w.1).nonneg w.2), p.extend_total k⟩

end HB
