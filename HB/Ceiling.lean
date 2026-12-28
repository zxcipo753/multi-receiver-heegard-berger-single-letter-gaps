module
public import HB.Coordinate

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB

variable {I Ω X : Type} {Y A : I → Type} [Fintype Ω] [Fintype X]
  [Fintype I] [Nonempty I] [∀ i, Fintype (Y i)] (s : Problem I Ω X Y A)

omit [Fintype I] [Nonempty I] in
theorem average_upper {G : Set (Point I)} {b : ℕ} (hb : 0 < b) (f : Fin b → Point I)
    (h : ∀ t, f t ∈ upper G) (z : Point I)
    (le : (∑ t, (1 / (b : ℝ)) • f t) ≤ z) :
    z ∈ convexHull ℝ (upper G) := by
  let m := ∑ t, (1 / (b : ℝ)) • f t
  let v := z - m
  have hv : 0 ≤ v := ⟨sub_nonneg.mpr le.1,fun i => sub_nonneg.mpr (le.2 i)⟩
  have w : ∑ _t : Fin b, (1 / (b : ℝ)) = 1 := by
    have hb' : (b : ℝ) ≠ 0 := by positivity
    simp [hb']
  have he : z = ∑ t, (1 / (b : ℝ)) • (f t + v) := by
    simp only [smul_add,sum_add_distrib,← sum_smul,w,one_smul]
    exact (add_sub_cancel _ _).symm
  rw [he]
  apply (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) w
  intro t _
  obtain ⟨u,hu,hl⟩ := h t
  exact subset_convexHull ℝ _ ⟨u,hu,hl.trans ⟨le_add_of_nonneg_right hv.1,fun i => le_add_of_nonneg_right (hv.2 i)⟩⟩

def sideBudget (Y : I → Type) [∀ i, Fintype (Y i)] := ∑ i, lg (Fintype.card (Y i))

theorem code_ceiling {b : ℕ} (hb : 0 < b) (c : Block I X Y A b) (r : Point I)
    (hr : blockPoint s c ≤ r) :
    (r.1 + sideBudget Y,r.2) ∈ convexHull ℝ (upper (commonPoints s)) := by
  let Z := Fin (2 ^ c.bits) × (∀ i, Fin b → Y i)
  let z : (Fin b → Ω) → Z := fun w => (c.encode (s.x ∘ w),fun i => s.y i ∘ w)
  let d := fun (t : Fin b) (i : I) (m : Z) => c.decode i m.1 (m.2 i) t
  let _ : Nonempty Z := ⟨z (fun _ => s.law.some_pos.choose)⟩
  have sz : lg (Fintype.card Z) = c.bits + (b : ℝ) * sideBudget Y := by
    have hn (i : I) : (Fintype.card (Y i) : ℝ) ≠ 0 := by
      let _ : Nonempty (Y i) := ⟨s.y i s.law.some_pos.choose⟩
      positivity
    simp only [Z,Fintype.card_prod,Fintype.card_pi,Fintype.card_fin,Nat.cast_mul,
      Nat.cast_prod,Nat.cast_pow,Nat.cast_ofNat,prod_const,card_univ]
    unfold lg sideBudget
    rw [Nat.cast_ofNat]
    rw [Real.logb_mul (by positivity) (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hn i)),
      Real.logb_prod _ _ (fun i _ => pow_ne_zero _ (hn i)),Real.logb_pow,
      Real.logb_self_eq_one (by norm_num),mul_one]
    simp only [Real.logb_pow,mul_sum,lg,Nat.cast_ofNat]
  refine average_upper hb _ (fun t => coordinate s t z (d t)) _ ?_
  constructor
  · rw [Prod.fst_sum]
    change ∑ t, 1 / (b : ℝ) * (H s.law s.x - cond (s.law.iid b) (fun w => s.x (w t)) z) ≤ _
    rw [← mul_sum]
    have h := information_sum s.law s.x z
    rw [sz] at h
    have ht : (c.bits : ℝ) / b ≤ r.1 := hr.1
    refine (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 1 / b)).trans ?_
    have hb' : (0 : ℝ) < b := by positivity
    refine le_trans (le_of_eq ?_) (add_le_add_left ht (sideBudget Y))
    field_simp
  · intro i
    rw [Prod.snd_sum,Finset.sum_apply]
    change ∑ t, 1 / (b : ℝ) * (s.law.iid b).mean (fun w => s.loss i (s.x (w t)) (d t i (z w))) ≤ _
    rw [← mul_sum]
    rw [← Law.mean_sum,one_div,inv_mul_eq_div]
    exact hr.2 i

theorem closed_ceiling (r : Point I) (h : r ∈ operationalRegion s) :
    (r.1 + sideBudget Y,r.2) ∈ region (commonPoints s) := by
  let f := fun u : Point I => (u.1 + sideBudget Y,u.2)
  have hf : Continuous f := by unfold f; fun_prop
  change r ∈ f ⁻¹' region (commonPoints s)
  refine closure_minimal ?_ (IsClosed.preimage hf isClosed_closure) h
  rintro u ⟨v,⟨b,hb,c,rfl⟩,hu⟩
  exact subset_closure (code_ceiling s hb c u hu)

theorem side_ceiling (d : I → ℝ) : C s d - Rstar s d ≤ (sideBudget Y : EReal) := by
  rw [EReal.sub_le_iff_le_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))]
  rw [add_comm,← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  apply le_iInf
  intro r
  rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← EReal.coe_add]
  exact iInf_le_of_le (⟨r.val + sideBudget Y,closed_ceiling s (r.val,d) r.property⟩ :
    {u : ℝ // (u,d) ∈ region (commonPoints s)}) le_rfl

end HB
