module
public import HB.Limits

@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Classical
namespace HB
variable {Ω X Y Z A B : Type} [Fintype Ω] {n k : ℕ}

def block (w : Word X (k*n)) (i : Fin k) (j : Fin n) := w (finProdFinEquiv (i,j))

theorem Law.block_sum (p : Law Ω) (f : Word Ω n → ℝ) :
    (p.iid (k*n)).mean (fun w => ∑ i : Fin k, f (block w i)) =
      (k : ℝ) * (p.iid n).mean f := by
  let e : Word Ω (k*n) ≃ Word (Word Ω n) k :=
    (finProdFinEquiv.symm.arrowCongr (Equiv.refl Ω)).trans (Equiv.curry _ _ _)
  calc
    _ = ((p.iid n).iid k).mean (fun w => ∑ i, f (w i)) := by
      apply Fintype.sum_equiv e
      intro w
      have eq : e w = block w := rfl
      rw [eq]
      simp only [Law.iid]
      rw [← Equiv.prod_comp (finProdFinEquiv (m := k) (n := n)) (fun i => p.p (w i)),
        Fintype.prod_prod_type]
      rfl
    _ = _ := by rw [Law.mean_sum ((p.iid n).iid k) (fun i w => f (w i))]; simp [Law.iid_one]

def pack (k b : ℕ) : Word (Fin (2^b)) k ≃ Fin (2^(k*b)) :=
  Fintype.equivOfCardEq (by simp [Word,← pow_mul,Nat.mul_comm])

def repeatDec {b : ℕ} (d : Fin (2^b) → Word Y n → Word A n)
    (m : Fin (2^(k*b))) (y : Word Y (k*n)) (s : Fin (k*n)) :=
  let ij := finProdFinEquiv.symm s
  d ((pack k b).symm m ij.1) (block y ij.1) ij.2

def repeatEnc {b : ℕ} (e : Word X n → Fin (2^b)) (w : Word X (k*n)) :=
  pack k b (fun i => e (block w i))

theorem repeat_loss (p : Law Ω) (x : Ω → X) (y : Ω → Y) (loss : X → A → ℝ)
    {b : ℕ} (e : Word X n → Fin (2^b)) (d : Fin (2^b) → Word Y n → Word A n)
    (hk : 0 < k) :
    (p.iid (k*n)).mean (fun w => ∑ s, loss (x (w s))
      (repeatDec d (repeatEnc e (x ∘ w)) (y ∘ w) s)) / ↑(k*n) =
    (p.iid n).mean (fun w => ∑ s, loss (x (w s)) (d (e (x ∘ w)) (y ∘ w) s)) / ↑n := by
  let f := fun w : Word Ω n => ∑ s, loss (x (w s)) (d (e (x ∘ w)) (y ∘ w) s)
  have eq (w : Word Ω (k*n)) :
      (∑ s, loss (x (w s)) (repeatDec d (repeatEnc e (x ∘ w)) (y ∘ w) s)) =
      ∑ i : Fin k, f (block w i) := by
    rw [← Equiv.sum_comp (finProdFinEquiv (m := k) (n := n)),Fintype.sum_prod_type]
    simp only [repeatDec,repeatEnc,Equiv.symm_apply_apply]
    rfl
  simp_rw [eq]
  rw [p.block_sum f,Nat.cast_mul,mul_div_mul_left _ _ (by positivity : (k : ℝ) ≠ 0)]

variable {I : Type} {S D : I → Type} (s : Problem I Ω X S D)

def again (k : ℕ) (c : Block I X S D n) : Block I X S D (k*n) :=
  ⟨k*c.bits,repeatEnc c.encode,fun i => repeatDec (c.decode i)⟩

theorem repeat_point (hk : 0 < k) (c : Block I X S D n) :
    blockPoint s (again k c) = blockPoint s c := by
  apply Prod.ext
  · change ((k*c.bits : ℕ) : ℝ) / ↑(k*n) = _
    rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (by positivity : (k : ℝ) ≠ 0)]
    rfl
  · exact funext fun i => repeat_loss s.law s.x (s.y i) (s.loss i) c.encode (c.decode i) hk

def achievable := upper {z | ∃ n, 0 < n ∧ ∃ c : Block I X S D n, blockPoint s c = z}

theorem at_multiple (z : Point I) (hz : z ∈ achievable s) :
    ∃ b : ℕ, 0 < b ∧ ∀ m : ℕ, 0 < m → b ∣ m →
      ∃ c : Block I X S D m, blockPoint s c ≤ z := by
  obtain ⟨_,⟨b,hb,c,rfl⟩,hc⟩ := hz
  refine ⟨b,hb,?_⟩
  rintro _ hm ⟨k,rfl⟩
  rw [mul_comm] at hm ⊢
  exact ⟨again k c,(repeat_point s (Nat.pos_of_mul_pos_right hm) c).le.trans hc⟩

theorem Rstar_nonnegative (d : I → ℝ) : 0 ≤ Rstar s d := by
  have h : operationalRegion s ⊆ {z : Point I | 0 ≤ z.1} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_fst)
    rintro z ⟨_,⟨b,hb,c,rfl⟩,h⟩
    exact le_trans (by change 0 ≤ (c.bits : ℝ) / b; positivity) h.1
  apply le_iInf
  intro r
  exact EReal.coe_nonneg.mpr (h r.property)

end HB
