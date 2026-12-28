module
public import HB.Numeric

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Converse

variable {E N : Type} [Fintype E] [Nonempty E] [Fintype N] [Nonempty N]

omit [Fintype E] [Nonempty N] in
theorem log_table (q a : Bool → E → N) {r : ℝ} (hr : 0 < r)
    (h : rho (relation q a) ≤ 128 / r) :
    lg (rho (relation q a)) ≤ 7 - lg r := by
  let z := Classical.arbitrary E
  let x := fun u : N => if u = q false z then (1 : ℝ) else 0
  let y := fun u : N => if u = q true z then (1 : ℝ) else 0
  have hx : unitVec x := by simp [unitVec,x,ite_pow]
  have hy : unitVec y := by simp [unitVec,y,ite_pow]
  have ht := form_le (relation q a) (fun _ => a false z) (fun _ => a true z) hx hy
  have hz : relation q a (q false z) (q true z) (a false z) (a true z) :=
    ⟨z,rfl,rfl,rfl,rfl⟩
  simp [form,x,y,ite_mul] at ht
  simp [matrix,hz] at ht
  have he : 128 / r = (2 : ℝ)^7 / r := by norm_num
  refine (logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) h).trans_eq ?_
  rw [he,logb_div (by positivity) hr.ne',show logb 2 ((2 : ℝ)^7) = _ from lg_pow 7]
  norm_num [lg]

theorem tagged_bounds (Q : Bool → Bool → E → N)
    (m : Fintype.card E = 2^30) (size : Fintype.card N = 256)
    (h : ∀ t, identifies (orient Q t) (orient Q (!t)))
    (hn : ∀ t, rho (relation (orient Q t) (orient Q (!t))) ≤ 128 / (6/5))
    (d : Bool → ℝ) (hd : 0 ≤ d) (hc : ∀ i, d i ≤ 1/2^12) :
    let s := source (obs Q) (ans Q)
    let t := perturbed (obs Q) (ans Q)
    Rstar s d ≤ (15 : ℝ) ∧
    ((lg (6/5) : ℝ) : EReal) ≤ L s 0 - Rstar s 0 ∧
    ((23/100 : ℝ) : EReal) < L s d - Rstar s d ∧
    Rstar t (fun _ => 1/2^12) ≤ ((15+1/2^10 : ℝ) : EReal) ∧
    ((23/100 : ℝ) : EReal) < L t (fun _ => 1/2^12) - Rstar t (fun _ => 1/2^12) := by
  intro s t
  let q := fun i b z => (b,Q i b z)
  have lm : lg (Fintype.card E) = 30 := by rw [m,Nat.cast_pow,Nat.cast_ofNat,lg_pow]; norm_num
  have lx : lg (Fintype.card (Bool × E)) = 31 := by
    rw [Fintype.card_prod,Fintype.card_bool,m,show 2 * 2^30 = (2:ℕ)^31 by norm_num,
      Nat.cast_pow,Nat.cast_ofNat,lg_pow]; norm_num
  have ly : lg (Fintype.card (Bool × N)) = 9 := by
    rw [Fintype.card_prod,Fintype.card_bool,size,show 2 * 256 = (2:ℕ)^9 by norm_num,
      Nat.cast_pow,Nat.cast_ofNat,lg_pow]; norm_num
  have po := fun p => tagged_table_post Q p (7 - lg (6/5)) h
    (fun i => log_table _ _ (by norm_num) (hn i))
  have op (v : Bool → ℝ) (hv : 0 ≤ v) : Rstar s v ≤ ((15 : ℝ) : EReal) := by
    have e := tagged_zero q (fun _ => Prod.fst) (by intros; rfl) v hv
    rw [lm,show (30:ℝ)/2 = 15 by norm_num] at e
    exact e
  have lb (v : Bool → ℝ) (hv : ∀ i, v i ≤ 1/2^12) :
      ((15+1/2^10+23/100 : ℝ) : EReal) < L s v := by
    apply lt_of_lt_of_le _ (lower _ _ _ 32 po (by norm_num) v)
    rw [EReal.coe_lt_coe_iff,lx,ly,Fintype.sum_bool,Fintype.card_prod,Fintype.card_bool,size]
    linarith only [ratio_tag,small_penalty 512 (by norm_num) (by norm_num),hv false,hv true]
  let u : Bool → ℝ := fun _ => 1/2^12
  have noisy : Rstar t u ≤ ((15+1/2^10 : ℝ) : EReal) := by
    have hp : 0 < lengthN := by unfold lengthN; positivity
    obtain ⟨c,cc⟩ := tagged_block lengthN q (fun _ => Prod.fst) (by intros; rfl)
    rw [m] at cc
    have ht : (15+1/2^10,u) ∈ operationalRegion t := by
      refine subset_closure ⟨_,⟨lengthN,hp,c,rfl⟩,cc.1.trans concrete_rate,fun i => ?_⟩
      refine (noisy_block (obs Q) (ans Q) hp c i).trans ?_
      exact (add_le_add (cc.2 i) le_rfl).trans (concrete_error.le.trans (by norm_num [u]))
    exact iInf_le_of_le (⟨_,ht⟩ : {r : ℝ // (r,u) ∈ operationalRegion t}) le_rfl
  refine ⟨op _ hd,?_,?_,noisy,?_⟩
  · refine le_trans ?_ (EReal.sub_le_sub (zero_lower _ _ _ po) (op 0 le_rfl))
    rw [← EReal.coe_sub,EReal.coe_le_coe_iff,lx,ly]
    linarith
  · have b := lb d hc
    have r := op d hd
    rw [EReal.lt_sub_iff_add_lt (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))]
    refine lt_of_le_of_lt (add_le_add le_rfl r) (lt_of_le_of_lt ?_ b)
    rw [← EReal.coe_add,EReal.coe_le_coe_iff]
    norm_num
  · have b := (lb u (fun _ => le_rfl)).trans_le (clean_le_noisy (obs Q) (ans Q)
        (seeds (Bool × N)) (fun i v z => (pick i z).getD v) u)
    rw [EReal.lt_sub_iff_add_lt (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))]
    refine lt_of_le_of_lt (add_le_add le_rfl noisy) ?_
    rw [add_comm,← EReal.coe_add]
    exact b

end HB.Converse
