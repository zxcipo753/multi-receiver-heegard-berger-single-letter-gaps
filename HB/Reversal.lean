module
public import HB.Limits

@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Classical Topology
namespace HB

theorem balanced_layout (n : ℕ) (hn : Even n) :
    ∃ t : Word Bool n, (∑ i, sgn (t i)) = 0 := by
  obtain ⟨b,h⟩ := hn
  let e := Fintype.equivOfCardEq (α := Fin n) (β := Bool × Fin b) (by simp; omega)
  refine ⟨fun i => (e i).1,?_⟩
  rw [Equiv.sum_comp e (fun j => sgn j.1)]
  simp [Fintype.sum_prod_type,sgn]

variable {E I A : Type} [Fintype E] [Nonempty E]

/-- A single permutation index works for every bit function of every question. -/
theorem copy_reversed {n : ℕ} (hn : Even n) (r : E ≃ E) (hr : Function.Involutive r) :
    ∃ (enc : Word E n → Fin (2 ^ bits (Fintype.card E) n))
      (mate : Fin (2 ^ bits (Fintype.card E) n) → Fin n → Fin n),
    ∀ q : E → A, ((uniform E).iid n).mean (fun z =>
      ∑ i, err (q (r (z i))) (q (z (mate (enc z) i)))) / n ≤ errorBound (Fintype.card E) n := by
  obtain ⟨t,ht⟩ := balanced_layout n hn
  let a := Classical.choice (layout_exists t)
  obtain ⟨send,read,good⟩ := a.book (E := E)
  let f := fun (b : Bool) (x : E) => if b then r x else x
  let u := fun z : Word E n => fun i => f (t i) (z i)
  have inv : Function.Involutive u := by
    intro z
    funext i
    dsimp [u,f]; split
    · exact hr _
    · rfl
  let e : Word E n ≃ Word E n := ⟨u,u,inv,inv⟩
  refine ⟨send ∘ u,fun m => a.mate (read m),fun q => ?_⟩
  let p := (uniform E).iid n
  let loss := fun z : Word E n => ∑ i, err (q (r (z i))) (q (z (a.mate (read (send (u z))) i)))
  have eq : p.mean loss = p.mean (loss ∘ u) := by
    unfold Law.mean
    rw [← Equiv.sum_comp e (fun z => p.p z * loss z)]
    rfl
  change p.mean loss / n ≤ _
  rw [eq]
  have h : p.mean (loss ∘ u) ≤ √((n : ℝ) * (Fintype.card E - (1 : ℝ))) := by
    refine (p.mean_mono ?_).trans a.expected
    intro z
    have k := a.copy_bound (fun b w => q (f b w)) z (read (send z))
    rw [ht,abs_zero,zero_add] at k
    have he (b : Bool) (w : E) : f (!b) w = r (f b w) := by
      cases b <;> simp [f,hr w]
    simp only [he] at k
    simp only [Function.comp_apply,loss,inv z]
    exact k.trans (good z)
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  unfold errorBound
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  by_cases hn' : n = 0
  · simp [hn']
  have nn : 0 < (n : ℝ) := by positivity
  rw [sqrt_mul nn.le,sqrt_div (sub_nonneg.mpr (by exact_mod_cast
    (Fintype.card_pos (α := E)) : (1 : ℝ) ≤ Fintype.card E))]
  apply le_of_eq
  have sp := sqrt_pos_of_pos nn
  field_simp
  nlinarith [congrArg (fun v => v * √((Fintype.card E : ℝ)-1)) (sq_sqrt nn.le)]

def reversed (r : E ≃ E) (q : I → E → A) : Problem I E E (fun _ => A) (fun _ => A) :=
  ⟨uniform E,id,q,fun i => hamming (q i ∘ r),hamming_family_nonneg (fun i => q i ∘ r)⟩

theorem reversed_block {n : ℕ} (hn : Even n) (r : E ≃ E) (hr : Function.Involutive r)
    (q : I → E → A) :
    ∃ c : Block I E (fun _ => A) (fun _ => A) n,
      blockPoint (reversed r q) c ≤
        ((bits (Fintype.card E) n : ℝ) / n,fun _ => errorBound (Fintype.card E) n) := by
  obtain ⟨enc,mate,h⟩ := copy_reversed (A := A) hn r hr
  exact ⟨⟨_,enc,fun _ m y => y ∘ mate m⟩,le_rfl,fun i => h (q i)⟩

def tagged (q : I → Bool → E → A) :
    Problem I (Bool × E) (Bool × E) (fun _ => A) (fun _ => A) :=
  ⟨uniform _,id,fun i z => q i z.1 z.2,fun i => hamming (fun z => q i (!z.1) z.2),
   by intros; unfold hamming; split <;> norm_num⟩

theorem tagged_block (n : ℕ) (q : I → Bool → E → A) (read : I → A → Bool)
    (hr : ∀ i b z, read i (q i b z) = b) :
    ∃ c : Block I (Bool × E) (fun _ => A) (fun _ => A) n,
      blockPoint (tagged q) c ≤
        ((bits (Fintype.card E) n : ℝ) / n,fun _ => errorBound (Fintype.card E) n) := by
  obtain ⟨enc,dec,h⟩ := copy_code n E A
  exact ⟨⟨_,enc,fun i => dec (read i)⟩,le_rfl,fun i => h (q i) (read i) (hr i)⟩

theorem tagged_zero (q : I → Bool → E → A) (read : I → A → Bool)
    (hr : ∀ i b z, read i (q i b z) = b) (d : I → ℝ) (hd : 0 ≤ d) :
    Rstar (tagged q) d ≤ ((lg (Fintype.card E) / 2 : ℝ) : EReal) := by
  let m := Fintype.card E
  have t : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have u := Real.tendsto_sqrt_atTop.comp t
  have a := (tendsto_const_nhds (x := 2 / log 2)).div_atTop u
  have b := (tendsto_const_nhds (x := lg (lg m + 2) + 1)).div_atTop t
  have v := ((tendsto_const_nhds (x := (m : ℝ) - 1)).div_atTop t).sqrt
  have w := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop u
  suffices (lg m / 2,d) ∈ operationalRegion (tagged q) from
    iInf_le_of_le (⟨_,this⟩ : {r : ℝ // (r,d) ∈ operationalRegion (tagged q)}) le_rfl
  have tend := ((tendsto_const_nhds (x := lg m / 2)).add a |>.add b).prodMk_nhds
    (tendsto_pi_nhds.mpr (fun i : I => (tendsto_const_nhds (x := d i)).add (v.add w)))
  simp only [add_zero,sqrt_zero] at tend
  refine mem_closure_of_tendsto tend ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨c,hc⟩ := tagged_block n q read hr
  exact ⟨_,⟨n,hn,c,rfl⟩,hc.trans ⟨rate_estimate m n Fintype.card_pos hn,
    fun i => le_add_of_nonneg_left (hd i)⟩⟩

end HB
