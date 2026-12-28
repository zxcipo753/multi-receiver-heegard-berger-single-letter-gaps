module
public import HB.Conversion
public import Mathlib.Analysis.Convex.Combination

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB

variable {Ω X Z : Type} [Fintype Ω] [Fintype X] [Fintype Z] (p : Law Ω)

theorem entropy_cap (x : Ω → X) : H p x ≤ lg (Fintype.card X) := by
  have h := gibbs (p.push x) (fun _ => 1) (by simp) (by simp)
    (r := Fintype.card X) (by simp)
  rw [Law.push_mean] at h
  simpa [H,lg,Law.push] using h

omit [Fintype Z] in
theorem cond_nn (x : Ω → X) (z : Ω → Z) : 0 ≤ cond p x z := by
  obtain ⟨i,_⟩ := p.some_pos
  let _ : Nonempty X := ⟨x i⟩
  rw [cond_eq]
  apply sum_nonneg
  intro j _
  let q := p.given x z (z j)
  apply mul_nonneg (p.nonneg _)
  exact neg_nonneg.mpr (Real.logb_nonpos (by norm_num) (q.nonneg _)
    ((single_le_sum (fun k _ => q.nonneg k) (mem_univ (x j))).trans_eq q.total))

theorem cond_top (x : Ω → X) (z : Ω → Z) : cond p x z ≤ H p x := by
  have h := refine_cond p x z (fun _ => ()) (by simp)
  have eq : H p (fun i => (x i,())) = H p x :=
    H_congr p (by simp)
  have e : H p (fun _ => ()) = 0 := by simp [H,Law.mass,p.total,lg]
  unfold cond at *
  rwa [eq,e,sub_zero] at h

theorem iid_H (x : Ω → X) (b : ℕ) :
    H (p.iid b) (fun w => x ∘ w) = ∑ _t : Fin b, H p x := by
  let q := p.push x
  have he : ((p.iid b).push (fun w => x ∘ w)).p = (q.iid b).p := by
    funext z
    change (p.iid b).mass _ z = ∏ t, p.mass x (z t)
    unfold Law.mass
    rw [Fintype.prod_sum (κ := fun _ : Fin b => Ω) (fun t o => if x o = z t then p.p o else 0)]
    apply sum_congr rfl
    intro w _
    simp only [Law.iid,Fintype.prod_ite_zero,funext_iff,Function.comp_apply]
    split <;> simp_all only
  have lawEq : (p.iid b).push (fun w => x ∘ w) = q.iid b := by
    generalize (p.iid b).push (fun w => x ∘ w) = u at *
    generalize q.iid b = v at *
    cases u; cases v; congr
  have pushH {D E : Type} [Fintype D] [Fintype E] (r : Law D) (f : D → E) :
      H (r.push f) id = H r f := by
    rw [Law.entropy_id,Law.push_mean]
    rfl
  rw [← pushH,lawEq]
  exact (Law.vector_entropy (fun _ : Fin b => q)).trans
    (sum_congr rfl fun _ _ => pushH p x)

theorem information_sum (x : Ω → X) {b : ℕ} (z : (Fin b → Ω) → Z) :
    (∑ t : Fin b, (H p x - cond (p.iid b) (fun w => x (w t)) z)) ≤ lg (Fintype.card Z) := by
  let q := p.iid b
  let u := fun (t : Fin b) (w : Fin b → Ω) => x (w t)
  let f := fun w : Fin b → Ω => x ∘ w
  have he : cond q f z ≤ ∑ t, cond q (u t) z := by
    have hv : cond q f z = cond q (view u univ) z := by
      apply cond_congr _ _ (fun _ _ => Iff.rfl)
      intros; simp [view,f,u,funext_iff]
    rw [hv,chain]
    exact sum_le_sum fun t _ => less_info q (u t)
      (fun w => (view u (past univ t) w,z w)) Prod.snd
  have hh : H q (fun w => (z w,f w)) = H q (fun w => (f w,z w)) :=
    H_congr q (by simp [and_comm])
  have hn := cond_nn q z f
  rw [sum_sub_distrib,← iid_H]
  change H q f - ∑ t, cond q (u t) z ≤ _
  unfold cond at hn he ⊢
  linarith only [hn,he,hh,entropy_cap q z]

end HB
