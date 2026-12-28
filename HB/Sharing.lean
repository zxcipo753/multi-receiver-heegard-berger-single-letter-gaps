module
public import HB.Repeat
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Topology
namespace HB.Sharing

variable {I Ω X : Type} {Y A : I → Type} [Fintype Ω] (s : Problem I Ω X Y A)
  {k n : ℕ} (c : Fin k → Block I X Y A n)

def package : (∀ i, Fin (2^(c i).bits)) ≃ Fin (2^∑ i, (c i).bits) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_pi,Fintype.card_fin,Finset.prod_congr rfl
    (fun i _ => Fintype.card_fin _),Finset.prod_pow_eq_pow_sum])

def concatenate : Block I X Y A (k*n) where
  bits := ∑ i, (c i).bits
  encode w := package c fun i => (c i).encode (block w i)
  decode j m y t :=
    let v := finProdFinEquiv.symm t
    (c v.1).decode j ((package c).symm m v.1) (block y v.1) v.2

theorem mean_blocks (p : Law Ω) (f : Fin k → Word Ω n → ℝ) :
    (p.iid (k*n)).mean (fun w => ∑ i : Fin k, f i (block w i)) =
      ∑ i, (p.iid n).mean (f i) := by
  let e : Word Ω (k*n) ≃ Word (Word Ω n) k :=
    (finProdFinEquiv.symm.arrowCongr (Equiv.refl Ω)).trans (Equiv.curry _ _ _)
  calc
    _ = ((p.iid n).iid k).mean (fun w => ∑ i, f i (w i)) := by
      apply Fintype.sum_equiv e
      intro w
      have eq : e w = block w := rfl
      rw [eq]
      simp only [Law.iid]
      rw [← Equiv.prod_comp (finProdFinEquiv (m := k) (n := n)) (fun i => p.p (w i)),
        Fintype.prod_prod_type]
      rfl
    _ = _ := by
      rw [Law.mean_sum ((p.iid n).iid k) (fun i w => f i (w i))]
      exact sum_congr rfl fun i _ => Law.iid_one _ _ _

theorem average : blockPoint s (concatenate c) =
    (1 / (k : ℝ)) • ∑ i, blockPoint s (c i) := by
  apply Prod.ext
  · simp only [blockPoint,concatenate,Prod.smul_fst,Prod.fst_sum,smul_eq_mul,
      Nat.cast_sum,Nat.cast_mul,← sum_div]
    rw [one_div,inv_mul_eq_div,← div_mul_eq_div_div,mul_comm (k : ℝ)]
  · funext j
    let f := fun i (w : Word Ω n) => ∑ t, s.loss j (s.x (w t))
      ((c i).decode j ((c i).encode (s.x ∘ w)) (s.y j ∘ w) t)
    have eq (w : Word Ω (k*n)) :
        (∑ t, s.loss j (s.x (w t))
          ((concatenate c).decode j ((concatenate c).encode (s.x ∘ w)) (s.y j ∘ w) t)) =
        ∑ i, f i (block w i) := by
      rw [← Equiv.sum_comp (finProdFinEquiv (m := k) (n := n)),Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro t _
      let g := fun u : Fin k × Fin n =>
        (c u.1).decode j ((c u.1).encode (block (s.x ∘ w) u.1))
          (block (s.y j ∘ w) u.1) u.2
      simp only [concatenate,(package c).symm_apply_apply]
      exact congrArg (fun u => s.loss j (s.x (w (finProdFinEquiv (i,t)))) (g u))
        (finProdFinEquiv.symm_apply_apply (i,t))
    simp only [blockPoint,Prod.smul_snd,Prod.snd_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      eq,mean_blocks,Nat.cast_mul,← sum_div]
    rw [one_div,inv_mul_eq_div,← div_mul_eq_div_div,mul_comm (k : ℝ)]

theorem mix (u v : Point I) (hu : u ∈ achievable s) (hv : v ∈ achievable s)
    (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) : a • u + (1-a) • v ∈ operationalRegion s := by
  obtain ⟨b,hb',hc⟩ := at_multiple s u hu
  obtain ⟨d,hd',he⟩ := at_multiple s v hv
  have hn := Nat.mul_pos hb' hd'
  obtain ⟨x,hx⟩ := hc (b*d) hn (dvd_mul_right b d)
  obtain ⟨y,hy⟩ := he (b*d) hn (dvd_mul_left d b)
  have ht := (tendsto_nat_floor_mul_div_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine mem_closure_of_tendsto ((ht.smul (tendsto_const_nhds (x := u))).add
    (((tendsto_const_nhds (x := (1:ℝ))).sub ht).smul (tendsto_const_nhds (x := v)))) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hmk : ⌊a * m⌋₊ ≤ m :=
    Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg m))
  obtain ⟨T,_,hT⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Fin m))) (n := ⌊a * m⌋₊) (by simpa)
  let c := fun i => if i ∈ T then x else y
  let w := fun i => if i ∈ T then u else v
  have hw (i) : blockPoint s (c i) ≤ w i := by
    unfold c w; split <;> assumption
  refine ⟨_,⟨m*(b*d),Nat.mul_pos hm hn,concatenate c,rfl⟩,?_⟩
  rw [average]
  have hl : (1 / (m:ℝ)) • ∑ i, blockPoint s (c i) ≤ (1 / (m:ℝ)) • ∑ i, w i := by
    constructor
    · rw [Prod.smul_fst,Prod.smul_fst,Prod.fst_sum,Prod.fst_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hw i).1) (by positivity)
    · intro j
      simp only [Prod.smul_snd,Prod.snd_sum,Pi.smul_apply,Finset.sum_apply]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hw i).2 j) (by positivity)
  refine hl.trans_eq ?_
  have e : ∑ i, w i = (T.card : ℝ) • u + ((m : ℝ) - T.card) • v := by
    rw [← sum_add_sum_compl T]
    have e₁ : ∑ i ∈ T, w i = ∑ _i ∈ T, u := sum_congr rfl fun i hi => by simp [w,hi]
    have e₂ : ∑ i ∈ Tᶜ, w i = ∑ _i ∈ Tᶜ, v :=
      sum_congr rfl fun i hi => by simp [w,mem_compl.mp hi]
    rw [e₁,e₂,sum_const,sum_const,card_compl,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ (m - T.card),Nat.cast_sub (hT ▸ hmk)]
  rw [e,hT,smul_add,smul_smul,smul_smul,one_div,inv_mul_eq_div,inv_mul_eq_div,sub_div,
    div_self (by positivity : (m : ℝ) ≠ 0)]
  rfl

theorem convex : Convex ℝ (operationalRegion s) := by
  intro u hu v hv a b ha hb hab
  let f := fun z : Point I × Point I => a • z.1 + b • z.2
  have hf : Continuous f := by unfold f; fun_prop
  have h : closure (achievable s ×ˢ achievable s) ⊆ f ⁻¹' operationalRegion s := by
    apply closure_minimal _ (IsClosed.preimage hf isClosed_closure)
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change a • x + b • y ∈ operationalRegion s
    rw [show b = 1-a by linarith]
    exact mix s x y hx hy a ha (by linarith)
  rw [closure_prod_eq] at h
  exact h (a := (u,v)) ⟨hu,hv⟩

theorem hull : region {z | ∃ n, 0 < n ∧ ∃ c : Block I X Y A n, blockPoint s c = z} =
    operationalRegion s := by
  exact Set.Subset.antisymm (closure_minimal
    (convexHull_min (show achievable s ⊆ operationalRegion s from subset_closure) (convex s))
    isClosed_closure) (closure_mono (subset_convexHull ℝ _))

end HB.Sharing
