module
public import HB.Sharing
public import HB.Active

@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Classical Topology
namespace HB
variable {Ω X Z I : Type} [Fintype Ω] [Fintype X] [Fintype Z] [Fintype I] (p : Law Ω)

theorem Law.mean_scale (a : ℝ) (f : Ω → ℝ) :
    p.mean (fun o => a * f o) = a * p.mean f := by
  unfold mean; rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Law.mean_comm {Z : Type} [Fintype Z] (q : Law Z) (f : Ω → Z → ℝ) :
    p.mean (fun i => q.mean (f i)) = q.mean (fun j => p.mean (fun i => f i j)) := by
  simp only [Law.mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Law.min_le (f : Ω → ℝ) : ∃ o, f o ≤ p.mean f := by
  let _ : Nonempty Ω := ⟨p.some_pos.choose⟩
  obtain ⟨o,_,ho⟩ := exists_min_image univ f univ_nonempty
  exact ⟨o,(p.mean_const (f o)).symm.le.trans (p.mean_mono fun j => ho _ (mem_univ j))⟩

omit [Fintype X] in
theorem Law.iid_mass (x : Ω → X) {n : ℕ} (z : Word X n) :
    (p.iid n).mass (fun w => x ∘ w) z = ∏ t, p.mass x (z t) := by
  unfold mass
  rw [Fintype.prod_sum (κ := fun _ : Fin n => Ω) (fun t o => if x o = z t then p.p o else 0)]
  apply sum_congr rfl
  intro w _
  simp only [Law.iid,Fintype.prod_ite_zero,funext_iff,Function.comp_apply]
  split <;> simp_all only

theorem Law.iid_expect (x : Ω → X) {n : ℕ} (f : Word X n → ℝ) :
    (p.iid n).mean (fun w => f (x ∘ w)) = ((p.push x).iid n).mean f := by
  rw [← p.iid n |>.mass_sum (fun w => x ∘ w) f]
  simp only [Law.iid_mass]
  rfl

namespace Typical

def miss (P : Prop) : ℝ := if P then 0 else 1

theorem miss_nn (P : Prop) : 0 ≤ miss P := by unfold miss; split <;> norm_num

def variance (f : Ω → ℝ) := p.mean fun o => (f o - p.mean f)^2

theorem chebyshev (f : Ω → ℝ) {ε : ℝ} (he : 0 < ε) {n : ℕ} (hn : 0 < n) :
    (p.iid n).mean (fun w => miss ((∑ i, f (w i)) ≤ n * (p.mean f + ε))) ≤
      variance p f / ε^2 / n := by
  have hn' : (0:ℝ) < n := by positivity
  let g := fun o => f o - p.mean f
  have hg : p.mean g = 0 := by simp [g,Law.mean_sub]
  have hv := p.variance hg (Function.Embedding.refl (Fin n)) (fun _ => 1) (by simp)
  simp only [Function.Embedding.refl_apply,Fintype.card_fin,one_mul] at hv
  let d := (n:ℝ) * ε
  have hd : 0 < d := by unfold d; positivity
  refine le_trans ((p.iid n).mean_mono (g := fun w => (∑ i, g (w i))^2 / d^2) ?_) ?_
  swap
  · rw [Law.mean_div,hv]
    change (n:ℝ) * variance p f / d^2 ≤ _
    unfold d
    apply le_of_eq; field_simp
  · intro w
    unfold miss
    split
    · positivity
    · rename_i h
      apply (one_le_div (by positivity : 0 < d^2)).mpr
      apply pow_le_pow_left₀ hd.le _ 2
      simp only [g,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold d; linarith

theorem union_bound (f : I → Ω → ℝ) {ε : ℝ} (he : 0 < ε) {n : ℕ} (hn : 0 < n) :
    (p.iid n).mean (fun w => miss (∀ i, (∑ t, f i (w t)) ≤ n * (p.mean (f i) + ε))) ≤
      (∑ i, variance p (f i) / ε^2) / n := by
  let g := fun i (w : Word Ω n) => miss ((∑ t, f i (w t)) ≤ n * (p.mean (f i) + ε))
  refine le_trans ((p.iid n).mean_mono (g := fun w => ∑ i, g i w) ?_) ?_
  swap
  · rw [Law.mean_sum,sum_div]
    exact sum_le_sum fun i _ => chebyshev p (f i) he hn
  · intro w
    unfold miss
    split
    · exact sum_nonneg fun _ _ => miss_nn _
    · rename_i h
      push Not at h
      obtain ⟨i,hi⟩ := h
      refine le_trans ?_ (single_le_sum (fun j _ => show 0 ≤ g j w from miss_nn _) (mem_univ i))
      simp [g,miss,not_le.mpr hi]

def density (x : Ω → X) (z : Ω → Z) (o : Ω) :=
  -lg (p.mass x (x o)) - lg (p.mass z (z o)) +
    lg (p.mass (fun j => (x j,z j)) (x o,z o))

omit [Fintype X] [Fintype Z] in
theorem density_mean (x : Ω → X) (z : Ω → Z) :
    p.mean (density p x z) = H p x - cond p x z := by
  simp only [density,H,cond,Law.mean,mul_add,mul_sub,mul_neg,sum_add_distrib,
    sum_sub_distrib,sum_neg_distrib]
  ring

omit [Fintype X] [Fintype Z] in
theorem density_word (x : Ω → X) (z : Ω → Z) {n : ℕ} (w : Word Ω n)
    (hw : 0 < (p.iid n).p w) (R : ℝ)
    (h : (∑ i, density p x z (w i)) ≤ n * R) :
    (p.iid n).mass (fun v => (x ∘ v,z ∘ v)) (x ∘ w,z ∘ w) ≤
      (2:ℝ)^(n * R) * (p.iid n).mass (fun v => x ∘ v) (x ∘ w) *
        (p.iid n).mass (fun v => z ∘ v) (z ∘ w) := by
  let g := fun i => (x i,z i)
  have e : (p.iid n).mass (fun v => (x ∘ v,z ∘ v)) (x ∘ w,z ∘ w) =
      (p.iid n).mass (fun v => g ∘ v) (g ∘ w) := by
    simp [Law.mass,g,funext_iff,forall_and]
  change 0 < ∏ i, p.p (w i) at hw
  have hp (f : Ω → ℝ) (hf : ∀ i, 0 < p.p i → 0 < f i) (i : Fin n) (_ : i ∈ univ) :
      f (w i) ≠ 0 :=
    (hf _ ((p.nonneg _).lt_of_ne (Ne.symm (prod_ne_zero_iff.mp hw.ne' i (mem_univ i))))).ne'
  have hx := hp (fun o => p.mass x (x o)) (p.mass_pos x)
  have hz := hp (fun o => p.mass z (z o)) (p.mass_pos z)
  have hg := hp (fun o => p.mass g (g o)) (p.mass_pos g)
  rw [e,Law.iid_mass,Law.iid_mass,Law.iid_mass]
  simp only [Function.comp_apply]
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2)
    (prod_pos fun i hi => (p.mass_nn _ _).lt_of_ne (hg i hi).symm)
    (mul_pos (mul_pos (by positivity) (prod_pos fun i hi => (p.mass_nn _ _).lt_of_ne (hx i hi).symm))
      (prod_pos fun i hi => (p.mass_nn _ _).lt_of_ne (hz i hi).symm))).mp
  rw [logb_mul (mul_ne_zero (by positivity) (prod_ne_zero_iff.mpr hx)) (prod_ne_zero_iff.mpr hz),
    logb_mul (by positivity) (prod_ne_zero_iff.mpr hx),logb_rpow (by norm_num) (by norm_num),
    logb_prod _ _ hg,logb_prod _ _ hx,logb_prod _ _ hz]
  simp only [density,lg,Nat.cast_ofNat,sum_add_distrib,sum_sub_distrib,sum_neg_distrib] at h
  unfold g; linarith

end Typical
end HB
