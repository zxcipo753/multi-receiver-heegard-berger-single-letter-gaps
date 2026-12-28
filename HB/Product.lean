module
public import HB.Rules

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB
namespace Law

variable {I K W P D E : Type} [Fintype I] [DecidableEq I] [Fintype K] [Fintype P] [Fintype W]

theorem vector_total (p : I → Law P) : (∑ z : I → P, ∏ i, (p i).p (z i)) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : I => P) (fun i x => (p i).p x)]
  simp [Law.total]

def vector (p : I → Law P) : Law (I → P) :=
  ⟨fun z => ∏ i, (p i).p (z i), fun z => prod_nonneg fun i _ => (p i).nonneg (z i), vector_total p⟩

theorem marginal_mean (p : I → Law P) (i : I) (f : P → ℝ) :
    (vector p).mean (fun z => f (z i)) = (p i).mean f := by
  let g := fun j a => (p j).p a * if i = j then f a else 1
  calc
    _ = ∑ z : I → P, ∏ j, g j (z j) := by
      apply sum_congr rfl
      intro z _
      simp only [g,prod_mul_distrib,vector,Fintype.prod_ite_eq]
    _ = ∏ j, ∑ a, g j a := (Fintype.prod_sum (κ := fun _ : I => P) g).symm
    _ = ∏ j, if i = j then (p j).mean f else 1 := by
      apply prod_congr rfl
      intro j _
      by_cases h : i = j <;> simp [g,h,Law.mean,Law.total]
    _ = _ := Fintype.prod_ite_eq _ _

omit [DecidableEq I] in
theorem mean_sum (p : Law K) (f : I → K → ℝ) :
    p.mean (fun a => ∑ i, f i a) = ∑ i, p.mean (f i) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem entropy_id (p : Law K) : H p id = p.mean (fun z => -lg (p.p z)) := by
  simp [H,mass]

theorem vector_entropy (p : I → Law P) :
    H (vector p) id = ∑ i, H (p i) id := by
  rw [entropy_id]
  calc
    _ = (vector p).mean (fun z => ∑ i, -lg ((p i).p (z i))) := by
      apply mean_congr
      intro z hz
      have h : (∏ i, (p i).p (z i)) ≠ 0 := hz.ne'
      simp only [vector,lg,Real.logb_prod _ _ (prod_ne_zero_iff.mp h),sum_neg_distrib]
    _ = _ := by
      rw [mean_sum]
      exact sum_congr rfl fun i _ => (marginal_mean p i (fun a => -lg ((p i).p a))).trans
        (entropy_id _).symm

theorem joint_entropy (p : Law W) (k : W → Law P) :
    H (p.extend k) id = H p id + p.mean (fun w => H (k w) id) := by
  simp only [entropy_id]
  rw [extend_mean]
  unfold mean
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  rw [← mul_add]
  rcases (p.nonneg w).eq_or_lt with he|hw
  · simp [← he]
  congr 1
  have hc := (k w).mean_const (-lg (p.p w))
  dsimp only [mean] at hc
  dsimp only
  rw [← hc]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rcases ((k w).nonneg v).eq_or_lt with he|hv
  · simp [← he]
  simp only [extend,lg,Real.logb_mul hw.ne' hv.ne']
  ring

variable [Nonempty P] (p : Law K) (w : K → W) (u : I → K → P)
def recouple := (p.push w).extend (fun b => vector (fun i => p.given (u i) w b))

theorem recouple_mean (i : I) (f : W → P → ℝ) :
    (p.recouple w u).mean (fun z => f z.1 (z.2 i)) =
      p.mean (fun z => f (w z) (u i z)) := by
  rw [recouple,extend_mean,push_mean]
  refine Eq.trans ?_ (p.tower (u i) w f)
  exact p.mean_congr fun z _ => marginal_mean _ i (f (w z))

theorem recouple_entropy : H (p.recouple w u) id =
    H p w + ∑ i, cond p (u i) w := by
  rw [recouple,joint_entropy,push_mean]
  simp only [vector_entropy,mean_sum]
  apply congrArg₂ (· + ·)
  · rw [entropy_id,push_mean]
    rfl
  · exact sum_congr rfl fun i _ => (cond_split p (u i) w (fun _ => id)).symm

omit [Nonempty P] in
theorem same_H (q : Law P) (a : K → D) (b : P → D)
    (h : ∀ f : D → ℝ, p.mean (f ∘ a) = q.mean (f ∘ b)) :
    H p a = H q b := by
  have eq (x : D) : p.mass a x = q.mass b x := by
    simpa [mean,mass] using h (fun y => if y = x then 1 else 0)
  simp only [H,eq]
  exact h (fun x => -lg (q.mass b x))

omit [Nonempty P] in
theorem same_cond (q : Law P) (a : K → D) (b : P → D) (c : K → E) (d : P → E)
    (h : ∀ f : D → E → ℝ, p.mean (fun i => f (a i) (c i)) =
      q.mean (fun j => f (b j) (d j))) :
    cond p a c = cond q b d :=
  congrArg₂ (· - ·) (same_H p q (fun i => (a i,c i)) (fun j => (b j,d j))
    (fun f => h (fun i j => f (i,j)))) (same_H p q c d (fun f => h (fun _ => f)))

end Law
end HB
