module
public import HB.Ceiling
public import HB.Repeat

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical
namespace HB
variable {Ω X Y Z : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype Z] (p : Law Ω)

theorem iid_conditional (x : Ω → X) (y : Ω → Y) (b : ℕ) :
    cond (p.iid b) (fun w => x ∘ w) (fun w => y ∘ w) = ∑ _ : Fin b, cond p x y := by
  have h : H (p.iid b) (fun w => (x ∘ w,y ∘ w)) =
      H (p.iid b) (fun w => (fun i => (x i,y i)) ∘ w) := by
    apply H_congr; intros; simp [funext_iff,forall_and]
  unfold cond
  rw [h,iid_H,iid_H,sum_sub_distrib]

theorem side_information_sum (x : Ω → X) (y : Ω → Y) {b : ℕ} (m : Word Ω b → Z) :
    (∑ t : Fin b, (cond p x y - cond (p.iid b) (fun w => x (w t))
      (fun w => (m w,y ∘ w)))) ≤ lg (Fintype.card Z) := by
  let q := p.iid b
  let u := fun (t : Fin b) (w : Word Ω b) => x (w t)
  let f := fun w : Word Ω b => x ∘ w
  let v := fun w : Word Ω b => y ∘ w
  let z := fun w => (m w,v w)
  have he : cond q f z ≤ ∑ t, cond q (u t) z := by
    have hv : cond q f z = cond q (view u univ) z := by
      apply cond_congr _ _ (fun _ _ => Iff.rfl)
      intros; simp [view,f,u,funext_iff]
    rw [hv,chain]
    exact sum_le_sum fun t _ => less_info q (u t)
      (fun w => (view u (past univ t) w,z w)) Prod.snd
  rw [sum_sub_distrib,← iid_conditional]
  refine (sub_le_sub le_rfl he).trans ?_
  change cmi q f m v ≤ _
  rw [swap]
  exact (sub_le_self _ (cond_nn _ _ _)).trans ((cond_top q m v).trans (entropy_cap q m))

theorem iid_update {b : ℕ} (t : Fin b) (f : Word Ω b → ℝ) :
    p.mean (fun o => (p.iid b).mean fun w => f (update w t o)) = (p.iid b).mean f := by
  let u := fun z : Ω × Word Ω b => (z.2 t,update z.2 t z.1)
  have inv : Involutive u := by
    intro z
    simp [u]
  let e : Ω × Word Ω b ≃ Ω × Word Ω b := ⟨u,u,inv,inv⟩
  let q := p.extend (fun _ => p.iid b)
  have h (z) : q.p z = q.p (e z) := by
    change p.p z.1 * (∏ i, p.p (z.2 i)) =
      p.p (z.2 t) * ∏ i, p.p (update z.2 t z.1 i)
    rw [← mul_prod_erase _ _ (mem_univ t),← mul_prod_erase _ (fun i => p.p (update z.2 t z.1 i)) (mem_univ t)]
    rw [update_self,mul_left_comm]
    congr 2
    exact prod_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1]
  have eq : q.mean (fun z => f (update z.2 t z.1)) = q.mean (fun z => f z.2) := by
    apply Fintype.sum_equiv e
    intro z
    rw [h z]; rfl
  unfold q at eq
  rw [extend_mean,extend_mean] at eq
  exact eq.trans (p.mean_const ((p.iid b).mean f))

def sideKernel (x : Ω → X) (y : Ω → Y) {b : ℕ} (t : Fin b)
    (enc : Word X b → Z) (y₀ : Y) (a : X) :=
  (p.iid b).push (fun w => (enc (update (x ∘ w) t a),update (y ∘ w) t y₀))

def assembleSide {b : ℕ} (t : Fin b) (z : Z × Word Y b) (v : Y) := (z.1,update z.2 t v)

omit [Fintype X] in
theorem side_test (x : Ω → X) (y : Ω → Y) {b : ℕ} (t : Fin b)
    (enc : Word X b → Z) (y₀ : Y) (f : X → Z × Word Y b → ℝ) :
    (p.extend (sideKernel p x y t enc y₀ ∘ x)).mean
      (fun z => f (x z.1) (assembleSide t z.2 (y z.1))) =
      (p.iid b).mean (fun w => f (x (w t)) (enc (x ∘ w),y ∘ w)) := by
  rw [← iid_update p t (fun w => f (x (w t)) (enc (x ∘ w),y ∘ w)),extend_mean]
  apply p.mean_congr; intro o _
  simp only [comp_apply,sideKernel,Law.push_mean,assembleSide,update_idem,update_self]
  apply Law.mean_congr
  intro w _
  have eq {D : Type} (a : Ω → D) : a ∘ update w t o = update (a ∘ w) t (a o) := by
    funext j; by_cases h : j = t <;> simp [h]
  rw [eq,eq]

omit [Fintype X] in
theorem side_cmi (x : Ω → X) (y : Ω → Y) {b : ℕ} (t : Fin b)
    (enc : Word X b → Z) (y₀ : Y) :
    cmi (p.extend (sideKernel p x y t enc y₀ ∘ x)) (x ∘ Prod.fst) Prod.snd (y ∘ Prod.fst) =
      cond p x y - cond (p.iid b) (fun w => x (w t)) (fun w => (enc (x ∘ w),y ∘ w)) := by
  let k := sideKernel p x y t enc y₀
  let q := p.extend (k ∘ x)
  let f := fun z : Ω × Z × Word Y b => assembleSide t z.2 (y z.1)
  have h : cond q (x ∘ Prod.fst) f = cond (p.iid b) (fun w => x (w t))
      (fun w => (enc (x ∘ w),y ∘ w)) := Law.same_cond _ _ _ _ _ _ (side_test p x y t enc y₀)
  unfold cmi
  apply congrArg₂ (· - ·)
  · apply Law.same_cond
    intro g; rw [extend_mean]; simp
  · refine Eq.trans ?_ h
    have split (z : Ω × Z × Word Y b) (hz : 0 < q.p z) : z.2.2 t = y₀ := by
      by_contra hn
      have h0 : (k (x z.1)).p z.2 = 0 := by
        apply sum_eq_zero
        intro w _
        refine ite_eq_right ?_
        intro he
        exact hn ((congrArg (fun v : Z × Word Y b => v.2 t) he).symm.trans (update_self _ _ _))
      change 0 < p.p z.1 * (k (x z.1)).p z.2 at hz
      simp [h0] at hz
    have hc : cond q (x ∘ Prod.fst) (fun z => (z.2,y z.1)) =
        cond q (x ∘ Prod.fst) (fun z => ((z.2.1,update z.2.2 t y₀),y z.1)) := by
      apply Law.same_cond
      intro g
      apply Law.mean_congr
      intro z hz
      rw [← split z hz,update_eq_self]
    refine hc.trans ?_
    apply cond_congr _ (fun _ _ => Iff.rfl)
    intro z w
    have eq (z : Ω × Z × Word Y b) :
        ((z.2.1,update z.2.2 t y₀),y z.1) = (((f z).1,update (f z).2 t y₀),(f z).2 t) := by
      simp [f,assembleSide]
    constructor
    · intro he
      simpa [assembleSide,f] using congrArg (fun u => assembleSide t u.1 u.2) he
    · intro he; rw [eq z,eq w,he]

end HB
