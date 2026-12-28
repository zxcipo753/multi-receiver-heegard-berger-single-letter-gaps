module
public import HB.Cover
public import HB.Product

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB
variable {E : Type} [Fintype E] {l : ℕ}

theorem uniform_total (A : Type) [Fintype A] [Nonempty A] : (∑ _ : A, (1 : ℝ) / Fintype.card A) = 1 := by
  simp [Fintype.card_ne_zero]

def uniform (A : Type) [Fintype A] [Nonempty A] : Law A :=
  ⟨fun _ => 1 / Fintype.card A, fun _ => div_nonneg zero_le_one (Nat.cast_nonneg (Fintype.card A)), uniform_total A⟩

theorem Law.mean_add (p : Law E) (f g : E → ℝ) :
    p.mean (fun i => f i + g i) = p.mean f + p.mean g := by
  simp [Law.mean,mul_add,sum_add_distrib]

theorem Law.mean_sub (p : Law E) (f g : E → ℝ) :
    p.mean (fun i => f i - g i) = p.mean f - p.mean g := by
  simp [Law.mean,mul_sub,sum_sub_distrib]

theorem Law.mean_div (p : Law E) (f : E → ℝ) (r : ℝ) :
    p.mean (fun i => f i / r) = p.mean f / r := by
  simp [Law.mean,mul_div_assoc,sum_div]

def err (a b : E) : ℝ := if a = b then 0 else 1
def hit (a b : E) : ℝ := if a = b then 1 else 0

omit [Fintype E] in
private theorem no_swap (x y : Word E l)
    (opt : ∀ σ : Shuffle l, ∑ i, err (x i) (y i) ≤ ∑ i, err (x i) (y (σ i)))
    (i j : Fin l) (hi : x i ≠ y i) (hj : x j ≠ y j) : x i ≠ y j := by
  intro eq
  have ne : i ≠ j := fun e => hi (e ▸ eq)
  let σ := Equiv.swap i j
  have bound (k : Fin l) :
      err (x k) (y (σ k)) + (if i = k then (1 : ℝ) else 0) ≤ err (x k) (y k) := by
    by_cases a : k = i
    · subst k; simp only [σ,Equiv.swap_apply_left,err,hi,eq_self,↓reduceIte]; simp [eq]
    by_cases b : k = j
    · subst k; simp only [σ,Equiv.swap_apply_right,err,hj,ne,↓reduceIte]
      split <;> norm_num
    · simp [σ,Equiv.swap_apply_of_ne_of_ne a b,Ne.symm a]
  have h := sum_le_sum (s := univ) fun k _ => bound k
  rw [sum_add_distrib,Fintype.sum_ite_eq] at h
  linarith [opt σ]

theorem match_cost (x y : Word E l) :
    ∃ σ : Shuffle l, 2 * (∑ i, err (x i) (y (σ i))) ≤
      ∑ a, |∑ i, (hit (x i) a - hit (y i) a)| := by
  obtain ⟨σ,_,opt⟩ := exists_min_image univ
    (fun σ : Shuffle l => ∑ i, err (x i) (y (σ i))) univ_nonempty
  let z := fun i => y (σ i)
  have o : ∀ τ : Shuffle l, ∑ i, err (x i) (z i) ≤ ∑ i, err (x i) (z (τ i)) :=
    fun τ => opt (τ.trans σ) (mem_univ _)
  have point (a : E) : |∑ i, (hit (x i) a - hit (y i) a)| =
      ∑ i, |hit (x i) a - hit (z i) a| := by
    rw [sum_sub_distrib,← Equiv.sum_comp σ (fun i => hit (y i) a),← sum_sub_distrib]
    by_cases hp : ∃ i, x i = a ∧ x i ≠ z i
    · obtain ⟨i,rfl,hi⟩ := hp
      have t (j) : 0 ≤ hit (x j) (x i) - hit (z j) (x i) := by
        by_cases h : x j = z j
        · simp [h]
        · simp [hit,Ne.symm (no_swap x z o i j hi h)]; split <;> norm_num
      rw [abs_of_nonneg (sum_nonneg (fun j _ => t j))]
      exact sum_congr rfl fun j _ => (abs_of_nonneg (t j)).symm
    · have t (j) : hit (x j) a - hit (z j) a ≤ 0 := by
        by_cases h : x j = a
        · have e : x j = z j := Classical.byContradiction fun n => hp ⟨j,h,n⟩
          simp [e]
        · simp [hit,h]; split <;> norm_num
      rw [abs_of_nonpos (sum_nonpos (fun j _ => t j)),← sum_neg_distrib]
      exact sum_congr rfl fun j _ => (abs_of_nonpos (t j)).symm
  refine ⟨σ,?_⟩
  simp_rw [point]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  change 2 * err (x i) (z i) ≤ _
  by_cases h : x i = z i
  · simp [h,err]
  have e (a) : |hit (x i) a - hit (z i) a| = hit (x i) a + hit (z i) a := by
    unfold hit
    split_ifs <;> norm_num
    grind
  simp_rw [e]
  norm_num [err,h,hit,sum_add_distrib]

theorem cover_approx [Nonempty E] (x y : Word E l)
    (a : Fin (listSize (Fintype.card E) l) → Shuffle l)
    (ha : ∀ x y : Word E l, SameType x y → ∃ i, ∀ s, x s = y (a i s)) :
    ∃ r, 2 * (∑ i, err (x i) (y (a r i))) ≤
      ∑ b, |∑ i, (hit (x i) b - hit (y i) b)| := by
  obtain ⟨σ,hσ⟩ := match_cost x y
  have h : SameType x (x ∘ σ.symm) := by
    intro b
    simpa [Fintype.card_subtype, Function.comp_def, sum_boole] using (Equiv.sum_comp σ.symm (fun i => if x i = b then (1 : ℕ) else 0)).symm
  obtain ⟨r,hr⟩ := ha _ _ h
  refine ⟨r,?_⟩
  have e : ∑ i, err (x i) (y (a r i)) = ∑ i, err (x i) (y (σ i)) := by
    apply Fintype.sum_equiv ((a r).trans σ.symm)
    intro i
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
    exact congrArg (fun b => err b (y (a r i))) (hr i)
  rw [e]
  exact hσ

end HB
