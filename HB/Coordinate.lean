module
public import HB.Tensor

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB

variable {I Ω X Z : Type} {Y A : I → Type} [Fintype Ω] [Fintype X] [Fintype Z]
  [Fintype I] [Nonempty I] [∀ i, Fintype (Y i)] (s : Problem I Ω X Y A)

theorem iid_eval (p : Law Ω) {b : ℕ} (t : Fin b) (f : Ω → ℝ) :
    (p.iid b).mean (fun w => f (w t)) = p.mean f :=
  Law.marginal_mean (fun _ : Fin b => p) t f

theorem common_bound (k : X → Law Z) (d : ∀ i, Z → Y i → A i) :
    let a : Common I X Y A Z Z Unit := ⟨k,id,fun _ _ => (),d,
      fun i _ _ h _ => congrArg (d i) h⟩
    commonCost s a ≤ H (jointLaw s k) (s.x ∘ Prod.fst) -
      cond (jointLaw s k) (s.x ∘ Prod.fst) Prod.snd := by
  intro a
  let q := jointLaw s k
  let x := s.x ∘ (@Prod.fst Ω Z)
  have e (i : I) : cmi q x (a.priv i ∘ Prod.snd) (fun z => (a.w z.2,s.y i z.1)) = 0 := by
    apply sub_eq_zero.mpr
    apply cond_congr _ (fun _ _ => Iff.rfl)
    intros; simp [a]
  have h : commonCost s a = univ.sup' univ_nonempty
      (fun i => cmi q x Prod.snd (s.y i ∘ Prod.fst)) := by
    change _ + ∑ i, cmi q x (a.priv i ∘ Prod.snd) (fun z => (a.w z.2,s.y i z.1)) = _
    rw [sum_eq_zero fun i _ => e i,add_zero]
    rfl
  rw [h]
  apply sup'_le
  intro i _
  have hm := markov_simple s.law s.x (s.y i) k id
  refine hm.le.trans ?_
  have hc := cond_top q (@Prod.snd Ω Z) (s.y i ∘ Prod.fst)
  have he : H q (fun z => (x z,z.2)) = H q (fun z => (z.2,x z)) :=
    H_congr q (by simp [and_comm])
  change cond q Prod.snd (s.y i ∘ Prod.fst) - cond q Prod.snd x ≤ H q x - cond q x Prod.snd
  unfold cond at *
  linarith only [hc,he]

theorem coordinate [Nonempty Z] {b : ℕ} (t : Fin b) (z : (Fin b → Ω) → Z)
    (d : ∀ i, Z → A i) :
    (H s.law s.x - cond (s.law.iid b) (fun w => s.x (w t)) z,
      fun i => (s.law.iid b).mean (fun w => s.loss i (s.x (w t)) (d i (z w)))) ∈
      upper (commonPoints s) := by
  let p := s.law.iid b
  let x := fun w : Fin b → Ω => s.x (w t)
  let k := p.given z x
  let q := jointLaw s k
  let v := s.x ∘ (@Prod.fst Ω Z)
  have test (f : X → Z → ℝ) :
      q.mean (fun o => f (v o) o.2) = p.mean (fun w => f (x w) (z w)) := by
    rw [show q = s.law.extend (k ∘ s.x) by rfl,extend_mean]
    exact (iid_eval s.law t (fun o => (k (s.x o)).mean (f (s.x o)))).symm.trans
      (p.tower z x f)
  have hx : H q v = H s.law s.x := by
    apply Law.same_H
    intro f
    exact (test (fun u _ => f u)).trans (iid_eval s.law t (f ∘ s.x))
  have hc : cond q v Prod.snd = cond p x z :=
    Law.same_cond q p v x Prod.snd z test
  let a : Common I X Y A Z Z Unit := ⟨k,id,fun _ _ => (),fun i b _ => d i b,
    by intro i c e h _; exact congrArg (fun b _ => d i b) h⟩
  refine ⟨_,⟨Z,Z,Unit,inferInstance,inferInstance,inferInstance,a,rfl⟩,?_,?_⟩
  · exact (common_bound s k (fun i b _ => d i b)).trans_eq (congrArg₂ (· - ·) hx hc)
  · exact fun i => (test (fun u a => s.loss i u (d i a))).le

end HB
