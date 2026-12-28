module
public import HB.Ceiling

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB
namespace Allocation

variable {Ω G J X R U V : Type} [Fintype Ω] [Fintype G] [LinearOrder G]
  [Fintype J] [LinearOrder J] [Fintype R] [Fintype U] [Fintype V] (p : Law Ω)

omit [Fintype U] in
theorem base (f : Ω → U) : cond p f (fun _ => ()) = H p f := by
  have h : H p (fun _ => ()) = 0 := by simp [H, Law.mass,p.total,lg]
  unfold cond
  rw [h,sub_zero]
  exact H_congr _ (by simp)

omit [Fintype U] [Fintype V] in
theorem symmetry (f : Ω → U) (g : Ω → V) :
    H p f - cond p f g = H p g - cond p g f := by
  unfold cond
  rw [H_congr p (f := fun i => (f i,g i)) (g := fun i => (g i,f i)) (by simp [and_comm])]
  ring

theorem separate (x : Ω → X) (r : G → Ω → R) (z : Ω → V)
    (reconstruct : ∀ i j, x i = x j ↔ ∀ g, r g i = r g j)
    (indep : H p x = ∑ g, H p (r g)) :
    (∑ g, (H p (r g) - cond p (r g) z)) ≤ H p x - cond p x z := by
  rw [sum_sub_distrib,indep]
  apply sub_le_sub le_rfl
  have h : cond p x z = cond p (view r univ) z := by
    apply cond_congr _ _ (fun _ _ => Iff.rfl)
    intro i j; simpa [view_eq] using reconstruct i j
  rw [h,chain]
  exact sum_le_sum fun g _ => less_info p (r g)
    (fun i => (view r (past univ g) i,z i)) Prod.snd

variable (u : J → Ω → U) (a : J → G)

def prior (g : G) := univ.filter fun j => a j < g
def through (g : G) := univ.filter fun j => a j ≤ g
def bucket (g : G) (i : Ω) (j : J) := if a j = g then some (u j i) else none

omit [Fintype Ω] [Fintype U] [Fintype J] [LinearOrder J] [Fintype G] in
theorem bucket_eq (g : G) (i l : Ω) :
    bucket u a g i = bucket u a g l ↔ ∀ j, a j = g → u j i = u j l := by
  constructor
  · intro h j hj
    simpa [bucket,hj] using congrFun h j
  · intro h
    funext j
    by_cases hj : a j = g <;> simp [bucket,hj,h]

omit [Fintype U] [LinearOrder J] in
theorem telescope :
    (∑ g, (H p (view u (through a g)) - H p (view u (prior a g)))) =
      H p (view u univ) := by
  have total : H p (view u univ) = H p (view (bucket u a) univ) := by
    apply H_congr
    intro i l
    simp only [view_eq,mem_univ,true_implies,bucket_eq]
    grind
  rw [total,← base,chain]
  apply sum_congr rfl
  intro g _
  unfold cond
  apply congrArg₂ (· - ·) <;> apply H_congr <;> intro i l
  · simp only [Prod.mk.injEq,view_eq,bucket_eq,past,through,mem_filter,mem_univ,
      true_and,eq_self,and_true]
    grind
  · simp only [Prod.mk.injEq,view_eq,bucket_eq,past,prior,mem_filter,mem_univ,
      true_and,eq_self,and_true]
    grind

omit [LinearOrder J] in
theorem credits (x : Ω → X) (r : G → Ω → R)
    (reconstruct : ∀ i j, x i = x j ↔ ∀ g, r g i = r g j)
    (indep : H p x = ∑ g, H p (r g)) :
    cond p (view u univ) x ≤
      ∑ g, (cond p (view u (through a g)) (r g) - H p (view u (prior a g))) := by
  have h := separate p x r (view u univ) reconstruct indep
  rw [symmetry p x] at h
  have h' : (∑ g, (H p (view u (through a g)) - cond p (view u (through a g)) (r g))) ≤
      H p (view u univ) - cond p (view u univ) x := by
    apply le_trans _ h
    apply sum_le_sum
    intro g _
    rw [symmetry]
    apply sub_le_sub le_rfl
    apply refine_cond
    simp only [view_eq,mem_univ,true_implies]
    exact fun i l e j _ => e j
  have t := telescope p u a
  rw [sum_sub_distrib] at t h' ⊢
  linarith

end Allocation
end HB
