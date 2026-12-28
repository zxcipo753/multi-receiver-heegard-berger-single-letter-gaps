module
public import HB.Matrix

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB
variable {U J E : Type} [Fintype U] [Fintype J] [Fintype E]

theorem posterior_bound [Nonempty U] [Nonempty J] (L : U → J → J → U → Prop)
    (u : E → U) (j : E → J) (i : E → J) (v : E → U)
    (valid : ∀ z, L (u z) (j z) (i z) (v z))
    (inj : Function.Injective (fun z => ((u z,j z),(i z,v z))))
    (p : Law E) :
    H p id - (H p u + H p j) / 2 - cond p i u - cond p v j ≤ lg (rho L) := by
  let x := fun a => √(p.mass u a)
  let y := fun a => √(p.mass j a)
  let k := p.given i u
  let l := p.given v j
  let b := fun z => x (u z) * y (j z) * (k (u z)).p (i z) * (l (j z)).p (v z)
  have hx : unitVec x := by simp [unitVec, x, sq_sqrt (p.mass_nn _ _)]
  have hy : unitVec y := by simp [unitVec, y, sq_sqrt (p.mass_nn _ _)]
  have hb := sampled L u j i v valid inj k l x y hx hy (fun _ => sqrt_nonneg _)
    (fun _ => sqrt_nonneg _)
  have bn (z : E) : 0 ≤ b z :=
    mul_nonneg (mul_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
      ((k _).nonneg _)) ((l _).nonneg _)
  have bp (z : E) (hz : 0 < p.p z) : 0 < b z :=
    mul_pos (mul_pos (mul_pos (sqrt_pos_of_pos (p.mass_pos u z hz))
      (sqrt_pos_of_pos (p.mass_pos j z hz))) (p.given_pos i u z hz)) (p.given_pos v j z hz)
  refine le_trans (le_of_eq ?_) (gibbs p b bn bp hb)
  rw [cond_eq, cond_eq]
  unfold H Law.mean
  rw [← sum_add_distrib, sum_div, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  rcases (p.nonneg z).eq_or_lt with he|hz
  · simp [← he]
  have xp : 0 < x (u z) := sqrt_pos_of_pos (p.mass_pos u z hz)
  have yp : 0 < y (j z) := sqrt_pos_of_pos (p.mass_pos j z hz)
  have kp : 0 < (k (u z)).p (i z) := p.given_pos i u z hz
  have lp : 0 < (l (j z)).p (v z) := p.given_pos v j z hz
  have mi : p.mass id (id z) = p.p z := by simp [Law.mass]
  simp only [mi]
  unfold b lg
  rw [logb_mul (by positivity) lp.ne', logb_mul (by positivity) kp.ne',
    logb_mul xp.ne' yp.ne']
  unfold x y k l logb
  rw [log_sqrt (p.mass_nn _ _), log_sqrt (p.mass_nn _ _)]
  ring

end HB
