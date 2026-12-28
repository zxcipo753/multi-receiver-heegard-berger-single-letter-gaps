module
public import HB.Binning

@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Classical Topology
namespace HB.Hash
open Typical
variable {Ω X U : Type} [Fintype Ω] [Fintype X] [Fintype U] [Nonempty U]
  (p : Law Ω) (x : Ω → X) (u : Ω → U)

def surprise (o : Ω) := -lg ((p.given u x (x o)).p (u o))

def prob {n : ℕ} (w : Word Ω n) := (Law.vector (p.given u x ∘ x ∘ w)).p (u ∘ w)

omit [Fintype X] in
theorem typical_prob {n : ℕ} (w : Word Ω n) (h : 0 < (p.iid n).p w) :
    prob p x u w = (2:ℝ)^(-(∑ i, surprise p x u (w i))) := by
  let r := fun i => (p.given u x (x (w i))).p (u (w i))
  change 0 < ∏ i, p.p (w i) at h
  have hp (i) (_ : i ∈ univ) : 0 < r i :=
    p.given_pos u x (w i) ((p.nonneg _).lt_of_ne (prod_ne_zero_iff.mp h.ne' i (mem_univ i)).symm)
  change ∏ i, r i = (2:ℝ)^(-(∑ i, -lg (r i)))
  rw [sum_neg_distrib,neg_neg]
  simp only [lg, Nat.cast_ofNat]
  rw [← logb_prod _ _ (fun i hi => (hp i hi).ne'),
    rpow_logb (by norm_num) (by norm_num) (prod_pos hp)]

omit [Fintype X] in
theorem low_tail {ε : ℝ} (he : 0 < ε) {n : ℕ} (hn : 0 < n) :
    (p.iid n).mean (fun w => miss (prob p x u w ≤ (2:ℝ)^(-(n:ℝ)*(cond p u x - ε)))) ≤
      variance p (fun o => -surprise p x u o) / ε^2 / n := by
  have h := chebyshev p (fun o => -surprise p x u o) he hn
  have e : p.mean (fun o => -surprise p x u o) = -cond p u x := by
    rw [cond_eq]
    simp [Law.mean,surprise]
  rw [e] at h
  refine le_trans ?_ h
  apply sum_le_sum
  intro w _
  rcases ((p.iid n).nonneg w).eq_or_lt with hw|hw
  · simp only [← hw,zero_mul,le_refl]
  apply mul_le_mul_of_nonneg_left _ hw.le
  dsimp only
  rw [typical_prob _ _ _ _ hw,sum_neg_distrib]
  unfold miss
  split_ifs <;> try norm_num
  rename_i no yes
  exact (no (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))).elim

omit [Fintype X] in
theorem high_tail {ε H : ℝ} (he : 0 < ε) (hh : cond p u x ≤ H) {n : ℕ} (hn : 0 < n) :
    (p.iid n).mean (fun w => miss ((2:ℝ)^(-(n:ℝ)*(H+ε)) ≤ prob p x u w)) ≤
      variance p (surprise p x u) / ε^2 / n := by
  have h := chebyshev p (surprise p x u) he hn
  rw [show p.mean (surprise p x u) = cond p u x from (cond_eq _ _ _).symm] at h
  refine le_trans ?_ h
  apply sum_le_sum
  intro w _
  rcases ((p.iid n).nonneg w).eq_or_lt with hw|hw
  · simp only [← hw,zero_mul,le_refl]
  apply mul_le_mul_of_nonneg_left _ hw.le
  dsimp only
  rw [typical_prob _ _ _ _ hw]
  unfold miss
  split_ifs <;> try norm_num
  rename_i no yes
  exact (no (rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n : (0:ℝ) ≤ n)]))).elim

def decay (ε : ℝ) (n : ℕ) := ((2:ℝ)^(-ε))^n

theorem thresholds {H h ε : ℝ} (he : 0 < ε) (hh : h ≤ H) {n : ℕ} (hn : 0 < n) :
    ∃ (b : ℕ) (a : Param (2^b)),
      (b:ℝ)/n ≤ H-h+4*ε+1/n ∧
      (if a.alpha = 1 then (0:ℝ) else (2:ℝ)^(-(n:ℝ)*(h-ε)) / a.alpha) ≤ decay ε n ∧
      a.alpha / ↑(2^b:ℕ) / (2:ℝ)^(-(n:ℝ)*(H+ε)) ≤ decay ε n := by
  let b := ⌈(n:ℝ)*(H-h+4*ε)⌉₊
  let t := (2:ℝ)^(-(n:ℝ)*(h-2*ε))
  let a : Param (2^b) := ⟨min 1 t,by unfold t; positivity,min_le_left _ _,by positivity⟩
  have hn' : (0:ℝ) < n := by positivity
  refine ⟨b,a,?_,?_,?_⟩
  · rw [div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne']
    unfold b
    rw [mul_comm _ (n:ℝ)]
    exact (Nat.ceil_lt_add_one (mul_nonneg hn'.le (by linarith))).le
  · split
    · unfold decay; positivity
    · rename_i ha
      have eq : a.alpha = t := (min_choice (1:ℝ) t).resolve_left ha
      rw [eq,decay,← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      unfold t
      rw [← rpow_sub (by norm_num : (0:ℝ) < 2)]
      exact le_of_eq (by congr 1; ring)
  · refine (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (min_le_right (1:ℝ) t) (by positivity)) (by positivity)).trans ?_
    unfold t decay
    rw [Nat.cast_pow,Nat.cast_ofNat,← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) (-ε),
      ← rpow_natCast,← rpow_sub (by norm_num : (0:ℝ) < 2),← rpow_sub (by norm_num : (0:ℝ) < 2)]
    apply rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    unfold b
    linarith [Nat.le_ceil ((n:ℝ)*(H-h+4*ε))]

end HB.Hash
