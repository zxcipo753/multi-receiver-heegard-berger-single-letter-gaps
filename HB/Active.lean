module
public import HB.SideTensor

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical
namespace HB
variable {I Ω X Z : Type} {Y A : I → Type} [Fintype Ω] [Fintype X] [Fintype Z]
  [Fintype I] [Nonempty I] [∀ i, Fintype (Y i)] (s : Problem I Ω X Y A) (i : I)

omit [Fintype X] [∀ j, Fintype (Y j)] in
theorem only_private (k : X → Law Z) (d : Z → Y i → A i)
    (fixed : ∀ j, A j) (h : ∀ j, j ≠ i → ∀ x, s.loss j x (fixed j) ≤ 1) :
    (cmi (jointLaw s k) (s.x ∘ Prod.fst) Prod.snd (s.y i ∘ Prod.fst),
      fun j => if j = i then errors s k (update (fun j _ _ => fixed j) i d) i else 1) ∈
      upper (commonPoints s) := by
  let z₀ := (k (s.x s.law.some_pos.choose)).some_pos.choose
  let u := fun j (z : Z) => if j = i then z else z₀
  let g : ∀ j, Z → Y j → A j := update (fun j _ _ => fixed j) i d
  let c : Common I X Y A Z Unit Z := ⟨k,fun _ => (),u,g,by
    intro j a b _ hp
    by_cases e : j = i
    · simp [u,e] at hp; rw [hp]
    · simp [g,update_of_ne e]⟩
  let q := jointLaw s k
  let x := s.x ∘ (@Prod.fst Ω Z)
  let v := fun j => cmi q x (c.priv j ∘ Prod.snd) (fun z => ((),s.y j z.1))
  refine ⟨_,⟨_,_,_,inferInstance,inferInstance,inferInstance,c,rfl⟩,?_,?_⟩
  · change univ.sup' univ_nonempty (fun j => cmi q x (fun _ => ()) (s.y j ∘ Prod.fst))
      + ∑ j, v j ≤ _
    rw [sum_eq_single i]
    · refine add_le_of_nonpos_of_le (sup'_le _ _ ?_) ?_
      · intro j _
        apply sub_nonpos.mpr
        exact le_of_eq (cond_congr _ (fun _ _ => Iff.rfl) (by simp))
      · apply le_of_eq
        unfold v cmi
        apply congrArg₂ (· - ·) <;> apply cond_congr _ (fun _ _ => Iff.rfl) <;>
          intros <;> simp [c,u]
    · intro j _ hj
      apply sub_eq_zero.mpr
      apply cond_congr _ (fun _ _ => Iff.rfl)
      intros; simp [c,u,hj]
    · simp
  · intro j
    by_cases e : j = i
    · subst j; simp [c,g]
    · simp only [ite_eq_right e]
      apply Law.mean_le
      intro z
      simpa only [c,g,update_of_ne e] using h j e (s.x z.1)

variable (fixed : ∀ j, A j) (h : ∀ j, j ≠ i → ∀ x, s.loss j x (fixed j) ≤ 1)

def keep (v : I → ℝ) (j : I) := if j = i then v i else 1

omit [Fintype X] in
include h in
theorem private_coordinate {b : ℕ} (c : Block I X Y A b) (t : Fin b) :
    (cond s.law s.x (s.y i) - cond (s.law.iid b) (fun w => s.x (w t))
      (fun w => (c.encode (s.x ∘ w),s.y i ∘ w)),
      fun j => if j = i then (s.law.iid b).mean (fun w =>
        s.loss i (s.x (w t)) (c.decode i (c.encode (s.x ∘ w)) (s.y i ∘ w) t)) else 1) ∈
      upper (commonPoints s) := by
  let y₀ := s.y i s.law.some_pos.choose
  let k := sideKernel s.law s.x (s.y i) t c.encode y₀
  let f := fun x (z : Fin (2^c.bits) × Word (Y i) b) => s.loss i x (c.decode i z.1 z.2 t)
  let d := fun (z : Fin (2^c.bits) × Word (Y i) b) v => c.decode i z.1 (update z.2 t v) t
  have he := only_private s i k d fixed h
  have hc := side_cmi s.law s.x (s.y i) t c.encode y₀
  have hl := side_test s.law s.x (s.y i) t c.encode y₀ f
  unfold errors jointLaw at he
  unfold k at he
  rw [hc,update_self] at he
  change (s.law.extend _).mean (fun z => s.loss i (s.x z.1) (d z.2 (s.y i z.1))) = _ at hl
  rw [hl] at he
  exact he

include h in
theorem private_code {b : ℕ} (hb : 0 < b) (c : Block I X Y A b)
    (z : Point I) (hz : blockPoint s c ≤ z) (w : Point I) (hw : (z.1,keep i z.2) ≤ w) :
    w ∈ convexHull ℝ (upper (commonPoints s)) := by
  refine average_upper hb _ (private_coordinate s i fixed h c) _ (le_trans ?_ hw)
  constructor
  · rw [Prod.fst_sum]
    let m := fun w => c.encode (s.x ∘ w)
    change ∑ t, 1 / (b : ℝ) * (cond s.law s.x (s.y i) -
      cond (s.law.iid b) (fun w => s.x (w t)) (fun w => (m w,s.y i ∘ w))) ≤ z.1
    rw [← mul_sum]
    have ht := side_information_sum s.law s.x (s.y i) m
    rw [Fintype.card_fin,Nat.cast_pow,lg,Nat.cast_ofNat,Real.logb_pow,
      Real.logb_self_eq_one (by norm_num),mul_one] at ht
    refine (mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 1 / b)).trans ?_
    rw [one_div,inv_mul_eq_div]
    exact hz.1
  · intro j
    rw [Prod.snd_sum,Finset.sum_apply]
    by_cases e : j = i
    · subst j
      simp only [keep,Pi.smul_apply,smul_eq_mul,Prod.smul_snd,↓reduceIte]
      rw [← mul_sum,← Law.mean_sum,one_div,inv_mul_eq_div]
      exact hz.2 i
    · have hb' : (b : ℝ) ≠ 0 := by positivity
      simp [keep,e,hb']

include h in
theorem one_active (d : I → ℝ) (hd : ∀ j, j ≠ i → 1 ≤ d j) :
    C s d ≤ Rstar s d := by
  let f := fun z : Point I => (z.1,fun j => if j = i then z.2 i else d j)
  have hf : Continuous f := by
    apply Continuous.prodMk continuous_fst
    apply continuous_pi
    intro j; by_cases e : j = i <;> simp [e] <;> fun_prop
  have hu : operationalRegion s ⊆ f ⁻¹' region (commonPoints s) := by
    refine closure_minimal ?_ (IsClosed.preimage hf isClosed_closure)
    rintro u ⟨_,⟨b,hb,c,rfl⟩,hc⟩
    refine subset_closure (private_code s i fixed h hb c u hc (f u) ?_)
    have hk := (show (u.1,keep i u.2) ≤ f u from ⟨le_rfl,fun j => by
      by_cases e : j = i
      · simp [keep,f,e]
      · simpa [keep,f,e] using hd j e⟩)
    exact hk
  apply le_iInf
  intro r
  have he : f (r.val,d) = (r.val,d) := by
    refine Prod.ext rfl ?_
    funext j; by_cases e : j = i <;> simp [f,e]
  have hr : f (r.val,d) ∈ region (commonPoints s) := hu r.property
  rw [he] at hr
  exact iInf_le_of_le (⟨_,hr⟩ : {x : ℝ // (x,d) ∈ region (commonPoints s)}) le_rfl

end HB
