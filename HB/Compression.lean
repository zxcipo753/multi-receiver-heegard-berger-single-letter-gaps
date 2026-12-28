module
public import HB.RandomBook

@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Classical Topology
namespace HB.Typical
variable {Ω X Z I : Type} [Fintype Ω] [Fintype X] [Fintype Z] [Fintype I]
  (p : Law Ω) (x : Ω → X) (z : Ω → Z) (l : I → X → Z → ℝ)

theorem frequency {R ε : ℝ} (hr : 0 ≤ R) (he : 0 < ε) (V : ℝ) :
    ∃ (n b : ℕ), 0 < n ∧ (b:ℝ) / n ≤ R + 3*ε ∧
    V / n + (2:ℝ)^((n:ℝ)*(R+ε)) / (↑(2^b : ℕ) : ℝ) ≤ ε := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu := tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop ht
  have hv := tendsto_const_nhds (x := V) |>.div_atTop ht
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (2:ℝ)^(-ε)) (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos he))
  obtain ⟨n,hn,hb,hc⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((hu.eventually_lt_const he).and ((hv.add hp).eventually_lt_const (by simpa using he)))).exists
  let b := ⌈(n:ℝ)*(R+2*ε)⌉₊
  have hnp : (0:ℝ) < n := by positivity
  refine ⟨n,b,hn,?_,?_⟩
  · rw [div_le_iff₀ hnp]
    have hh := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)*(R+2*ε) by positivity)
    have h := (div_lt_iff₀ hnp).mp hb
    unfold b; linarith
  · refine le_trans (add_le_add le_rfl ?_) hc.le
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) (-ε)]
    rw [← rpow_natCast,← rpow_sub (by norm_num : (0:ℝ) < 2)]
    apply rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    linarith only [Nat.le_ceil ((n:ℝ)*(R+2*ε))]

theorem compress (nn : ∀ i u v, 0 ≤ l i u v) (M : ℝ) (hm : 0 ≤ M)
    (bound : ∀ i u v, l i u v ≤ M) (ε : ℝ) (he : 0 < ε) :
    ∃ (n b : ℕ) (enc : Word X n → Fin (2^b)) (dec : Fin (2^b) → Word Z n),
      0 < n ∧ (b:ℝ) / n ≤ H p x - cond p x z + 3*ε ∧
      ∀ i, (p.iid n).mean (fun w => ∑ t, l i (x (w t)) (dec (enc (x ∘ w)) t)) / n ≤
        p.mean (fun o => l i (x o) (z o)) + ε + M * ε := by
  let f := fun i o => l i (x o) (z o)
  let d := density p x z
  let R := H p x - cond p x z
  let V := variance p d / ε^2 + ∑ i, variance p (f i) / ε^2
  obtain ⟨n,b,hn,hb,hc⟩ := frequency (sub_nonneg.mpr (cond_top p x z)) he V
  let q := p.iid n
  let Xn := fun w : Word Ω n => x ∘ w
  let Zn := fun w : Word Ω n => z ∘ w
  let T := (2:ℝ)^((n:ℝ)*(R+ε))
  let g := fun u v => q.mass (fun w => (Xn w,Zn w)) (u,v) ≤ T * q.mass Xn u * q.mass Zn v ∧
    ∀ i, (∑ t, l i (u t) (v t)) ≤ n * (p.mean (f i) + ε)
  have hbad : q.mean (fun w => miss (g (Xn w) (Zn w))) ≤ V / n := by
    have hu := union_bound p f he hn
    have hv := chebyshev p d he hn
    unfold V
    rw [add_div]
    refine le_trans ?_ (add_le_add hv hu)
    rw [← Law.mean_add]
    apply sum_le_sum
    intro w _
    rcases (q.nonneg w).eq_or_lt with h|h
    · change q.p w * _ ≤ q.p w * _
      rw [← h,zero_mul,zero_mul]
    · apply mul_le_mul_of_nonneg_left _ h.le
      by_cases h₁ : (∑ i, d (w i)) ≤ n * (p.mean d + ε)
      · have ht : p.mean d = R := density_mean p x z
        have h₂ := density_word p x z w h (R+ε) (by rwa [ht] at h₁)
        have h₃ : g (Xn w) (Zn w) ↔ ∀ i, (∑ t, f i (w t)) ≤ n * (p.mean (f i) + ε) :=
          and_iff_right h₂
        simp only [h₃,show miss ((∑ i, d (w i)) ≤ n * (p.mean d + ε)) = 0 by simp [miss,h₁],zero_add,le_refl]
      · simp only [miss,h₁,↓reduceIte]; split_ifs <;> norm_num
  obtain ⟨enc,dec,hbook⟩ := random_book q Xn Zn T (by unfold T; positivity) g
    (fun _ _ h => h.1) (2^b) (by positivity)
  let fail := fun w => miss (g (Xn w) (dec (enc (Xn w))))
  have bf : q.mean fail ≤ ε := hbook.trans ((add_le_add hbad le_rfl).trans hc)
  refine ⟨n,b,enc,dec,hn,hb,fun i => ?_⟩
  let cost := fun w : Word Ω n => ∑ t, l i (x (w t)) (dec (enc (Xn w)) t)
  have hnp : (0:ℝ) < n := by positivity
  have h0 : 0 ≤ p.mean (f i) :=
    (p.mean_const 0).symm.le.trans (p.mean_mono fun o => nn _ _ _)
  change q.mean cost / n ≤ p.mean (f i) + ε + M * ε
  rw [← Law.mean_div]
  have h (w) : cost w / n ≤ p.mean (f i) + ε + M * fail w := by
    unfold fail miss
    split
    · rename_i hw
      rw [mul_zero,add_zero,div_le_iff₀ hnp,mul_comm]
      exact hw.2 i
    · rw [mul_one]
      refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg h0 he.le))
      rw [div_le_iff₀ hnp]
      refine (sum_le_sum (s := univ) (fun t _ => bound i (x (w t)) (dec (enc (Xn w)) t))).trans_eq ?_
      simp [mul_comm]
  refine (q.mean_mono h).trans ?_
  rw [Law.mean_add,Law.mean_const,Law.mean_scale]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bf hm)

end HB.Typical
