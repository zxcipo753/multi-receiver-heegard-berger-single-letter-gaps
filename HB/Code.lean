module
public import HB.Discrepancy

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB
variable {E A : Type} [Fintype E] [Nonempty E] {n : ℕ}

theorem split_uniform (g : Word (Bool × E) n → ℝ) :
    ((uniform (Bool × E)).iid n).mean g =
      ((uniform Bool).iid n).mean (fun t => ((uniform E).iid n).mean fun z =>
        g (fun i => (t i,z i))) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => E)
  unfold Law.mean
  rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  simp [Law.iid,uniform,mul_pow,mul_assoc,mul_comm,mul_left_comm,e]
  rfl

def errorBound (m n : ℕ) := √(((m : ℝ)-1) / n) + 1 / √(n : ℝ)

theorem copy_code (n : ℕ) (E A : Type) [Fintype E] [Nonempty E] :
    ∃ (enc : Word (Bool × E) n → Fin (2 ^ bits (Fintype.card E) n))
      (dec : (A → Bool) → Fin (2 ^ bits (Fintype.card E) n) → Word A n → Word A n),
    ∀ (q : Bool → E → A) (readTag : A → Bool), (∀ b z, readTag (q b z) = b) →
      ((uniform (Bool × E)).iid n).mean (fun w => ∑ i,
        hamming (fun x : Bool × E => q (!x.1) x.2) (w i)
          (dec readTag (enc w) (fun s => q (w s).1 (w s).2) i)) / n ≤
        errorBound (Fintype.card E) n := by
  let layout := fun t : Word Bool n => Classical.choice (layout_exists t)
  choose send receive good using fun t => (layout t).book (E := E)
  let enc := fun w : Word (Bool × E) n => send (Prod.fst ∘ w) (Prod.snd ∘ w)
  let dec := fun (readTag : A → Bool) m (y : Word A n) =>
    let t := readTag ∘ y
    y ∘ (layout t).mate (receive t m)
  refine ⟨enc,dec,?_⟩
  intro q reader hr
  rw [split_uniform]
  let p := (uniform Bool).iid n
  let r := (uniform E).iid n
  have bound (t : Word Bool n) :
      r.mean (fun z => ∑ i, hamming (fun x : Bool × E => q (!x.1) x.2) (t i,z i)
        (dec reader (enc (fun s => (t s,z s))) (fun s => q (t s) (z s)) i)) ≤
      |∑ i, sgn (t i)| + √((n : ℝ) * (Fintype.card E - (1 : ℝ))) := by
    refine le_trans (r.mean_mono (g := fun z => |∑ i, sgn (t i)| + (layout t).discrepancy z) ?_) ?_
    · intro z
      have eq : reader ∘ (fun s => q (t s) (z s)) = t := funext fun i => hr _ _
      dsimp only [dec]
      rw [eq]
      exact ((layout t).copy_bound q z (receive t (send t z))).trans
        (add_le_add le_rfl (good t z))
    · rw [Law.mean_add,Law.mean_const]
      exact add_le_add le_rfl (layout t).expected
  apply le_trans (div_le_div_of_nonneg_right (p.mean_mono bound) (by positivity))
  rw [Law.mean_add, Law.mean_const]
  apply le_trans (div_le_div_of_nonneg_right (add_le_add (tag_bound n) le_rfl) (by positivity))
  unfold errorBound
  rw [sqrt_mul (by positivity),sqrt_div (sub_nonneg.mpr (by exact_mod_cast
    (Fintype.card_pos (α := E)) : (1 : ℝ) ≤ Fintype.card E))]
  by_cases h : n = 0
  · simp [h]
  have e := Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))
  apply le_of_eq
  field_simp
  nlinarith [congrArg (fun a => a * √((Fintype.card E : ℝ)-1)) e]

end HB
