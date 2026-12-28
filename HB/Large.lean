module
public import HB.Mesh
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Sparse
open Grid

open Converse

theorem budget (t : ℕ) (ht : 1 ≤ t) :
    (2:ℝ)^(2*t)*2*((2:ℝ)^(16*t))^(4*2^(16*t)) < exp (((2:ℝ)^(14*t))^2) := by
  have small : 68*t ≤ (2:ℕ)^(12*t) := by
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [Nat.mul_succ 12,pow_add]
      nlinarith
  let m : ℕ := 2^(16*t)
  have high : 2*t+1 + 16*t*(4*m) ≤ 2^(14*t*2) := by
    rw [show 14*t*2 = 12*t+16*t by omega,pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right m small)
    have hm : 1 ≤ m := Nat.one_le_pow _ _ (by decide)
    nlinarith
  rw [← pow_succ,← pow_mul,← pow_add,← pow_mul]
  let a := 2*t+1 + 16*t*(4*m)
  have e := pow_lt_pow_left₀ exp_one_gt_two (by norm_num) (show a ≠ 0 by unfold a; omega)
  rw [← exp_nat_mul,mul_one] at e
  exact e.trans_le (exp_le_exp.mpr (by exact_mod_cast high))

variable {N : Type} [Fintype N]
theorem family_relation (t : ℕ) (ht : 1 ≤ t) (size : Fintype.card N = 2^(16*t)) :
    ∃ s : Finset (Rec N), #s = 2^(62*t) ∧ ∀ b,
      rho (relation (orient (pairQ s) b) (orient (pairQ s) (!b))) ≤ 8*(2:ℝ)^(14*t) := by
  let q : ℕ := 2^(2*t)
  let A : ℕ := 2^(14*t)
  have hq : 1 < q := one_lt_pow₀ (by decide) (by omega)
  let : NeZero q := ⟨by omega⟩
  obtain ⟨d,h⟩ := lottery (N := N) hq A (by rw [size]; unfold q A; push_cast; exact budget t ht)
  obtain ⟨c,hc⟩ : ∃ c, 2^(62*t) ≤ #{x | d x = c} := by
    by_contra! bad
    have b := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Fin q)).Nonempty)
      (fun c _ => bad c)
    rw [sum_card_fiberwise_eq_card_filter] at b
    simp only [mem_univ,filter_true,card_univ,Rec,Fintype.card_prod,size,sum_const,
      Fintype.card_fin,smul_eq_mul,q,← pow_add] at b
    rw [show 2*t+62*t = 16*t+16*t+(16*t+16*t) by omega] at b
    exact lt_irrefl _ b
  obtain ⟨s,hs,m⟩ := exists_subset_card_eq hc
  refine ⟨s,m,fun b => ?_⟩
  have nz : Nonempty N := Fintype.card_pos_iff.mp (by rw [size]; positivity)
  let v := Classical.arbitrary N
  let a := fun i : N => if i = v then (1:ℝ) else 0
  have ha : unitVec a := by simp [unitVec,a,ite_pow]
  refine csSup_le ⟨_,(fun _ => v),(fun _ => v),a,a,ha,ha,rfl⟩ ?_
  rintro _ ⟨f,g,x,y,hx,hy,rfl⟩
  let z : Query N q := (c,b,f,g)
  have hr : 2 ≤ (2:ℕ)^(8*t) := show 1 < (2:ℕ)^(8*t) from one_lt_pow₀ (by decide) (by omega)
  have e := norm _ A hr (N := N) (by rw [size,← pow_mul,show 8*t*2 = 16*t by omega])
    (by unfold q A; rw [size,← pow_add,show 2*t+14*t = 16*t by omega]) z d (h z) x y hx hy
  unfold A at e
  push_cast at e
  refine le_trans ?_ e
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases hl : relation (orient (pairQ s) b) (orient (pairQ s) (!b)) i j (f i) (g j)
  · have he : d (recAt z (i,j)) = c := by
      obtain ⟨w,hi,hj,hf,hg⟩ := hl
      change d (turn b ((i,j),(f i,g j))) = c
      rw [← hf,← hg,← hi,← hj]
      unfold orient
      rw [records]
      exact (mem_filter.mp (hs w.property)).2
    simp only [matrix,hl,mat,mark,he,show z.1 = c from rfl,↓reduceIte,mul_one]
    rw [← abs_mul]
    exact le_abs_self _
  · simp only [matrix,hl,↓reduceIte,mul_zero,mat,mark]
    split <;> positivity

end HB.Sparse
