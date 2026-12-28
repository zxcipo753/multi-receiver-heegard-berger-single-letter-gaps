module
public import HB.Entropy

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB
variable {U J E : Type} [Fintype U] [Fintype J]

def matrix (L : U → J → J → U → Prop) (f : U → J) (g : J → U) (u : U) (j : J) : ℝ :=
  if L u j (f u) (g j) then 1 else 0

def form (L : U → J → J → U → Prop) (f : U → J) (g : J → U) (x : U → ℝ) (y : J → ℝ) :=
  ∑ u, ∑ j, x u * y j * matrix L f g u j

def unitVec {I : Type} [Fintype I] (x : I → ℝ) := ∑ i, x i ^ 2 = 1

/-- Bilinear variational definition of the maximal Euclidean operator norm. -/
def values (L : U → J → J → U → Prop) := {r : ℝ | ∃ f g x y, unitVec x ∧ unitVec y ∧ r = form L f g x y}
def rho (L : U → J → J → U → Prop) : ℝ := sSup (values L)

theorem unitVec.sq_le {x : U → ℝ} (hx : unitVec x) (u : U) : x u ^ 2 ≤ 1 :=
  (single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ u)).trans_eq hx

theorem form_le (L : U → J → J → U → Prop) (f : U → J) (g : J → U) {x : U → ℝ} {y : J → ℝ}
    (hx : unitVec x) (hy : unitVec y) : form L f g x y ≤ rho L := by
  refine le_csSup ?_ ⟨f,g,x,y,hx,hy,rfl⟩
  refine ⟨∑ _ : U, ∑ _ : J, (1 : ℝ), ?_⟩
  rintro _ ⟨a,b,v,w,hv,hw,rfl⟩
  refine sum_le_sum fun u _ => sum_le_sum fun j _ => ?_
  unfold matrix
  split
  · rw [mul_one]
    nlinarith [hv.sq_le u, hw.sq_le j, sq_nonneg (v u - w j)]
  · simp

def tables (k : U → Law J) : Law (U → J) where
  p f := ∏ i, (k i).p (f i)
  nonneg _ := prod_nonneg fun _ _ => (k _).nonneg _
  total := by
    rw [← Fintype.prod_sum (κ := fun _ : U => J) (fun i j => (k i).p j)]
    simp [Law.total]

theorem tables_at (k : U → Law J) (i : U) (j : J) :
    (tables k).mass (fun f => f i) j = (k i).p j := by
  let a := fun (u : U) (v : J) => if u = i ∧ v ≠ j then (0 : ℝ) else (k u).p v
  calc
    _ = ∑ f : U → J, ∏ u, a u (f u) := by
      unfold Law.mass
      apply sum_congr rfl
      intro f _
      by_cases he : f i = j
      · simp only [he, ↓reduceIte, tables]
        apply prod_congr rfl
        intro u _
        by_cases h : u = i <;> simp [a,h,he]
      · simp only [he, ↓reduceIte]
        exact (prod_eq_zero (mem_univ i) (by simp [a,he])).symm
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : U => J) a,
        prod_eq_single i (fun u _ h => by simp [a,h,Law.total]) (by simp)]
      have e (v : J) : a i v = if v = j then (k i).p v else 0 := by
        by_cases h : v = j <;> simp [a,h]
      simp [e]

variable [Fintype E]

theorem sampled (L : U → J → J → U → Prop) (u : E → U) (j : E → J) (i : E → J) (v : E → U)
    (valid : ∀ z, L (u z) (j z) (i z) (v z))
    (inj : Function.Injective (fun z => ((u z,j z),(i z,v z))))
    (k : U → Law J) (l : J → Law U) (x : U → ℝ) (y : J → ℝ)
    (hx : unitVec x) (hy : unitVec y) (px : ∀ a, 0 ≤ x a) (py : ∀ b, 0 ≤ y b) :
    ∑ z, x (u z) * y (j z) * (k (u z)).p (i z) * (l (j z)).p (v z) ≤ rho L := by
  let w := fun z => x (u z) * y (j z)
  let hit := fun (f : U → J) (g : J → U) z =>
    if f (u z) = i z ∧ g (j z) = v z then w z else 0
  have fixed (f : U → J) (g : J → U) : ∑ z, hit f g z ≤ rho L := by
    let s := univ.filter (fun z => f (u z) = i z ∧ g (j z) = v z)
    let q := fun z => (u z,j z)
    let W := fun a : U × J => x a.1 * y a.2 * matrix L f g a.1 a.2
    have hi : Set.InjOn q (s : Set E) := by
      intro a ha b hb eq
      obtain ⟨fa,ga⟩ := (mem_filter.mp ha).2
      obtain ⟨fb,gb⟩ := (mem_filter.mp hb).2
      have eq₁ : u a = u b := congrArg Prod.fst eq
      have eq₂ : j a = j b := congrArg Prod.snd eq
      apply inj
      simp [← fa, ← fb, ← ga, ← gb,eq₁,eq₂]
    calc
      _ = ∑ z ∈ s, w z := (sum_filter _ _).symm
      _ = ∑ a ∈ s.image q, W a := by
        rw [sum_image hi]
        apply sum_congr rfl
        intro z hz
        obtain ⟨fa,ga⟩ := (mem_filter.mp hz).2
        simp [q,W,matrix,w,fa,ga,valid]
      _ ≤ ∑ a, W a := sum_le_univ_sum_of_nonneg fun a =>
        mul_nonneg (mul_nonneg (px _) (py _)) (by unfold matrix; split <;> norm_num)
      _ ≤ _ := by rw [Fintype.sum_prod_type]; exact form_le L f g hx hy
  let P := tables k
  let Q := tables l
  calc
    _ = P.mean (fun f => Q.mean fun g => ∑ z, hit f g z) := by
      simp only [Law.mean, mul_sum]
      rw [sum_comm (f := fun f g => ∑ z, P.p f * (Q.p g * hit f g z))]
      simp_rw [sum_comm (s := (univ : Finset (U → J))) (t := (univ : Finset E))]
      rw [sum_comm (s := (univ : Finset (J → U)))]
      apply sum_congr rfl
      intro z _
      rw [← tables_at k (u z) (i z), ← tables_at l (j z) (v z)]
      change w z * P.mass _ _ * Q.mass _ _ = _
      simp only [Law.mass, mul_sum, sum_mul]
      apply sum_congr rfl
      intro g _
      apply sum_congr rfl
      intro f _
      unfold hit
      split_ifs <;> simp_all only [and_self, not_true_eq_false, and_false, false_and,
        zero_mul,mul_zero]
      ring
    _ ≤ _ := P.mean_le fun f => Q.mean_le (fixed f)

end HB
