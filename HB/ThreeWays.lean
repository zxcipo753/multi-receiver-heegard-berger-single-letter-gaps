module
public import HB.Price
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Sparse
open Grid

open Converse
variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (y a : Bool → X → Y)

omit [Fintype Y] [Nonempty Y] in
theorem point (b : ℕ) (enc : X → Fin (2^b)) (dec : Bool → Fin (2^b) → Y)
    (d : Bool → ℝ) (good : ∀ i x, hamming (a i) x (dec i (enc x)) ≤ d i) :
    ((b:ℝ),d) ∈ operationalRegion (source y a) := by
  let c : Block Bool X (fun _ => Y) (fun _ => Y) 1 :=
    ⟨b,fun w => enc (w 0),fun i m _ _ => dec i m⟩
  refine subset_closure ⟨_,⟨1,by decide,c,rfl⟩,by simp [blockPoint,c],?_⟩
  intro i
  simp only [blockPoint,Nat.cast_one,div_one,Fin.sum_univ_one]
  exact Law.mean_le _ (fun w => good i (w 0))

omit [Fintype Y] in
theorem idle : ((0:ℝ),fun _ => (1:ℝ)) ∈ operationalRegion (source y a) := by
  simpa only [Nat.cast_zero] using point y a 0 (fun _ => 0)
    (fun _ _ => Classical.arbitrary Y) (fun _ => 1) (by intros; unfold hamming; split <;> norm_num)

omit [Nonempty Y] in
theorem one (b : ℕ) (e : Fintype.card Y = 2^b) (i : Bool) :
    ((b:ℝ),fun j => if j = i then (0:ℝ) else 1) ∈ operationalRegion (source y a) := by
  let f : Y ≃ Fin (2^b) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,e])
  apply point y a b (f ∘ a i) (fun _ => f.symm)
  intro j x
  simp only [Function.comp_apply,f.symm_apply_apply]
  by_cases hj : j = i
  · simp [hj,hamming]
  · simp only [hj,↓reduceIte,hamming]; split <;> norm_num

variable {N E : Type} [Fintype N] [Nonempty N] [Fintype E] [Nonempty E]
    (Q : Bool → Bool → E → N) (t : ℕ)
def saving (d : Bool → ℝ) := 1 - max (d false) (d true)

theorem three_ways (size : Fintype.card N = 2^(16*t)) (m : Fintype.card E = 2^(62*t))
    (d : Bool → ℝ) (hd : 0 ≤ d) (h : ∀ i, d i < 1) :
    Rstar (source (obs Q) (ans Q)) d ≤ ((baseline t d - t*saving d:ℝ):EReal) := by
  let s := source (obs Q) (ans Q)
  have r : Rstar s 0 ≤ ((31*t:ℝ):EReal) := by
    have a := tagged_zero (fun i b z => (b,Q i b z)) (fun _ => Prod.fst)
      (by intros; rfl) 0 le_rfl
    rw [m,Nat.cast_pow,Nat.cast_ofNat,lg_pow] at a
    refine a.trans_eq ?_
    push_cast
    congr 1
    ring
  have hr := r.trans_lt (EReal.coe_lt_coe_iff.mpr (show 31*(t:ℝ) < 31*t+1 by linarith))
  unfold Rstar boundary at hr
  obtain ⟨u,hu⟩ := iInf_lt_iff.mp hr
  have rate := EReal.coe_lt_coe_iff.mp hu
  obtain ⟨i,hi⟩ : ∃ i : Bool, d i ≤ d (!i) := by
    rcases le_total (d false) (d true) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  let b := 16*t+1
  let w : Fin 3 → ℝ := ![1-d (!i),d (!i)-d i,d i]
  let z : Fin 3 → Point Bool :=
    ![(u.val,0),((b:ℝ),fun j => if j = i then 0 else 1),(0,fun _ => 1)]
  have hw : ∀ j ∈ univ, 0 ≤ w j := by
    intro j _
    fin_cases j
    · exact sub_nonneg.mpr (h _).le
    · exact sub_nonneg.mpr hi
    · exact hd _
  have sw : ∑ j, w j = 1 := by simp [w,Fin.sum_univ_succ]
  have hz : ∀ j ∈ univ, z j ∈ operationalRegion s := by
    intro j _
    fin_cases j
    · exact u.property
    · exact one _ _ _ (by rw [Fintype.card_prod,Fintype.card_bool,size,pow_succ,mul_comm]) _
    · exact idle _ _
  have p := (Sharing.convex s).sum_mem hw sw hz
  let B := (1-d (!i))*u.val + (d (!i)-d i)*b
  have e : (∑ j, w j • z j) = (B,d) := by
    refine Prod.ext ?_ ?_
    · simp [w,z,Fin.sum_univ_succ,B]
    · funext j
      cases i <;> cases j <;> simp [w,z,Fin.sum_univ_succ]
  rw [e] at p
  refine iInf_le_of_le (⟨B,p⟩ : {x : ℝ // (x,d) ∈ operationalRegion s}) (EReal.coe_le_coe_iff.mpr ?_)
  have le := mul_le_mul_of_nonneg_left rate.le (sub_nonneg.mpr (h (!i)).le)
  unfold B b baseline saving
  push_cast
  cases i <;> simp only [Bool.not_false,Bool.not_true] at hi le ⊢
  · rw [max_eq_right hi]
    linarith only [le,h true]
  · rw [max_eq_left hi]
    linarith only [le,h false]

end HB.Sparse
