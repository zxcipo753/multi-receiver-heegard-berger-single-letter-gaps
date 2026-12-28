module
public import HB.Divergence
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Family
open Groups Function

open Sparse Real

theorem scale_pair (D : ℝ) (hD : 0 ≤ D) (lt : D < 1) (k : ℕ) (hk : 2 ≤ k)
    (t : ℕ) (ht : 1 ≤ t) (a B : ℝ) (small : a < t*(1-D)-7)
    (big : (2:ℝ)^(16*t+1) ≤ B) :
    witness (fun _ : Fin k => D) B ((k/2:ℕ)*a) := by
  let n := k/2
  let c := k-2*n
  let : NeZero n := ⟨by unfold n; omega⟩
  let e : Fin k ≃ Index Bool n c := Fintype.equivOfCardEq (by simp [Index,n,c]; omega)
  obtain ⟨X,Y,fx,fy,ny,s,sz,dem,H⟩ := large_pair t ht
  let v := Classical.arbitrary Y
  let u := many s Unit id v n c
  let r := fun _ : Bool => D
  let d := fun _ : Index Bool n c => D
  have hd : 0 ≤ d := fun _ => hD
  have h := H r (fun _ => hD) (fun _ => lt)
  have g : (a:EReal) < L s r - Rstar s r := by
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) h.2
    simpa [saving,r] using small
  obtain ⟨op,gap⟩ := strict_many s Unit id v d hd (baseline t r - t*saving r) a
    (fun _ => ⟨h.1,g⟩)
  refine ⟨Word X n × Unit,Word X n × Unit,Y,_,inferInstance,inferInstance,fy,
    (fun x => sideFinite (Fin c) (e x)),rename u e,
    renameDemand u e (demand_many s Unit id v n c dem),?_,
    ((rename_code u e d).trans op).trans_lt (EReal.coe_lt_top _),
    gap.trans_le (rename_gap u e (fun _ => D))⟩
  intro i
  change (Fintype.card (side (Fin n × Bool) (Fin c) Y Y (e i)) : ℝ) ≤ B
  have y : (Fintype.card Y:ℝ) ≤ B := by rw [sz,Nat.cast_pow,Nat.cast_ofNat]; exact big
  cases e i <;> exact y

theorem linear_family (D : ℝ) (hD : 0 ≤ D) (lt : D < 1) :
    ∃ B : ℕ, ∀ k : ℕ, 2 ≤ k →
      witness (fun _ : Fin k => D) B ((k/2:ℕ):ℝ) := by
  obtain ⟨t,h⟩ := exists_nat_gt (8/(1-D))
  have p : 0 < (t:ℝ) := lt_trans (div_pos (by norm_num) (sub_pos.mpr lt)) h
  have ht : 1 ≤ t := by exact_mod_cast (show 0 < (t:ℝ) from p)
  refine ⟨2^(16*t+1),fun k hk => ?_⟩
  simpa only [mul_one] using scale_pair D hD lt k hk t ht 1 (↑(2^(16*t+1):ℕ))
    (by linarith [(div_lt_iff₀ (by linarith : 0 < 1-D)).mp h]) (by push_cast; exact le_rfl)

theorem polynomial_family (D : ℝ) (hD : 0 ≤ D) (lt : D < 1) :
    ∃ b : ℕ, ∀ k : ℕ, 2 ≤ k →
      witness (fun _ : Fin k => D) ((k:ℝ)^b) ((k/2:ℕ)*(lg k+1)) := by
  obtain ⟨a,ha⟩ := exists_nat_gt (9/(1-D))
  have da : 0 < 1-D := sub_pos.mpr lt
  have ap : 0 < (a:ℝ) := lt_trans (by positivity) ha
  have lower := (div_lt_iff₀ da).mp ha
  refine ⟨32*a+1,fun k hk => ?_⟩
  have kp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have kp' : (0:ℝ) < k := by linarith
  have l : 1 ≤ lg k := lg_two.ge.trans (logb_le_logb_of_le (by norm_num) (by norm_num) kp)
  let m := ⌈lg k⌉₊
  have lm : lg k ≤ m := Nat.le_ceil _
  have ml : (m:ℝ) ≤ 2*lg k := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ lg k)]
  have ht : 1 ≤ a*m := Nat.mul_pos (by exact_mod_cast ap) (by exact_mod_cast
    (show (0:ℝ) < m by linarith))
  apply scale_pair D hD lt k hk (a*m) ht
  · push_cast
    linarith only [l,lm,mul_lt_mul_of_pos_right lower (show (0:ℝ) < m by linarith)]
  · apply (logb_le_logb (b := 2) (by norm_num) (by positivity) (by positivity)).mp
    rw [show logb 2 ((2:ℝ)^(16*(a*m)+1)) = _ from lg_pow _,logb_pow]
    push_cast
    simp only [lg, Nat.cast_ofNat] at *
    linarith [mul_le_mul_of_nonneg_left ml ap.le]

end HB.Family
