module
public import HB.Conditional

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB
variable {Ω A B C X : Type} [Fintype Ω] (p : Law Ω)

theorem less_info [Fintype A] [Fintype B] [Fintype C] (x : Ω → A) (g : Ω → B)
    (f : B → C) : cond p x g ≤ cond p x (f ∘ g) := by
  obtain ⟨i,_⟩ := p.some_pos
  let : Nonempty A := ⟨x i⟩
  rw [cond_eq p x (f ∘ g)]
  have h := cond_test p x g (fun b => (p.given x (f ∘ g) (f b)).p)
    (fun _ => Law.nonneg _) (fun j hj => p.given_pos x (f ∘ g) j hj)
    (r := 1) (fun _ => le_of_eq (Law.total _))
  simpa only [Real.logb_one,lg,add_zero,Function.comp_apply] using h

theorem data_processing [Fintype X] [Fintype A] [Fintype B] [Fintype C]
    (x : Ω → X) (a : X → A) (g : Ω → B) (w : Ω → C) :
    cmi p (a ∘ x) w g ≤ cmi p x w g := by
  have eq (f : Ω → B) : cond p x f =
      cond p (a ∘ x) f + cond p x (fun i => (a (x i),f i)) := by
    refine Eq.trans ?_ (cond_chain p x (a ∘ x) f)
    apply cond_congr p _ (fun _ _ => Iff.rfl)
    simp
    exact fun _ _ h => congrArg a h
  let k := fun i => (w i,g i)
  have eq' : cond p x k = cond p (a ∘ x) k + cond p x (fun i => (a (x i),k i)) := by
    refine Eq.trans ?_ (cond_chain p x (a ∘ x) k)
    apply cond_congr p _ (fun _ _ => Iff.rfl)
    simp
    exact fun _ _ h => congrArg a h
  have h := less_info p x (fun i => (a (x i),k i)) (fun b => (b.1,b.2.2))
  change cond p x _ ≤ cond p x (fun i => (a (x i),g i)) at h
  change cond p (a ∘ x) g - cond p (a ∘ x) k ≤ cond p x g - cond p x k
  rw [eq,eq']
  linarith

def penalty (d : ℕ) (K : ℝ) := lg (1 + ((d : ℝ) - 1) * (2 : ℝ)^(-K))

theorem fano [Fintype A] [Fintype B] (x : Ω → A) (g : Ω → B) (a : B → A)
    (K : ℝ) : cond p x g ≤ K * p.mean (fun i => hamming x i (a (g i))) +
      penalty (Fintype.card A) K := by
  let k := fun b u => if u = a b then (1 : ℝ) else (2 : ℝ)^(-K)
  have kp (b u) : 0 < k b u := by unfold k; split <;> positivity
  have kt (b) : ∑ u, k b u ≤ 1 + ((Fintype.card A : ℝ) - 1) * (2 : ℝ)^(-K) := by
    have e (u) : k b u = (if u = a b then 1 - (2 : ℝ)^(-K) else 0) + (2 : ℝ)^(-K) := by
      unfold k
      split <;> ring
    simp only [e, sum_add_distrib, Fintype.sum_ite_eq', sum_const, card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  apply (cond_test p x g k (fun b u => (kp b u).le) (fun i _ => kp _ _) kt).trans
  apply le_of_eq
  unfold penalty Law.mean
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : x i = a (g i)
  · simp [hamming,k,h,lg]
  · simp [hamming,k,h,lg,logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1),
      mul_comm]

theorem private_rate [Fintype X] [Fintype A] [Fintype B] [Fintype C]
    (x : Ω → X) (a : X → A) (g : Ω → B) (w : Ω → C) (d : C × B → A) (K : ℝ) :
    cond p (a ∘ x) g ≤ cmi p x w g +
      K * p.mean (fun i => hamming a (x i) (d (w i,g i))) + penalty (Fintype.card A) K := by
  have h := data_processing p x a g w
  have k := fano p (a ∘ x) (fun i => (w i,g i)) d K
  unfold cmi at *
  change cond p (a ∘ x) _ ≤ K * p.mean (fun i => hamming a (x i) (d (w i,g i))) + _ at k
  linarith

end HB
