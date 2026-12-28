module
public import HB.SmallGroups

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB.Split
variable {I B Ω X Y A K J U : Type} [Fintype Ω] [Fintype I] [Fintype B]
  (p : Law Ω) (x : Ω → X) (y : I → B → Ω → Y) (a : I → B → X → A)

def digits : Problem (I × B) Ω X (fun _ => Y) (fun _ => A) :=
  ⟨p, x, fun i => y i.1 i.2, fun i => hamming (a i.1 i.2), hamming_family_nonneg (fun i : I × B => a i.1 i.2)⟩

def whole : Problem I Ω X (fun _ => B → Y) (fun _ => B → A) :=
  ⟨p, x, fun i o b => y i b o, fun i => hamming (fun z b => a i b z), hamming_family_nonneg (fun i z b => a i b z)⟩

variable [Fintype K] [Fintype J] [LinearOrder J] [Fintype U]
  (l : Layers (I × B) X (fun _ => Y) (fun _ => A) K J U)

def merge : Layers I X (fun _ => B → Y) (fun _ => B → A) K J U where
  kernel := l.kernel
  u := l.u
  recv i := univ.biUnion fun b => l.recv (i,b)
  live j := by
    obtain ⟨⟨i,b⟩,h⟩ := l.live j
    exact ⟨i,mem_biUnion.mpr ⟨b,mem_univ _,h⟩⟩
  decode i k v b := l.decode (i,b) k (v b)
  localRule := by
    intro i c d h
    funext v b
    exact congrFun (l.localRule (i,b) c d ((view_eq _ _ _ _).mpr fun j hj =>
      (view_eq _ _ _ _).mp h j (mem_biUnion.mpr ⟨b,mem_univ _,hj⟩))) (v b)

variable [Fintype Y]
theorem merge_cost : listCost (whole p x y a) (merge l) ≤ listCost (digits p x y a) l := by
  apply sub_le_sub _ le_rfl
  apply sum_le_sum
  intro j _
  apply Layers.charge_le
  intro i hi
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp hi
  refine le_trans ?_ (l.le_charge (digits p x y a) j (i,b) hb)
  apply refine_cond
  intro c d h
  simp only [Prod.mk.injEq,view_eq,past,mem_filter,merge,whole,digits] at h ⊢
  exact ⟨fun r hr => h.1 r ⟨mem_biUnion.mpr ⟨b,mem_univ _,hr.1⟩,hr.2⟩,congrFun h.2 b⟩

omit [Fintype Y] [Fintype J] [Fintype U] in
theorem merge_loss (i : I) :
    errors (whole p x y a) (merge l).kernel (merge l).decode i ≤
      ∑ b, errors (digits p x y a) l.kernel l.decode (i,b) := by
  unfold errors
  rw [← Law.mean_sum]
  apply Law.mean_mono
  intro z
  let f := fun b => a i b (x z.1)
  let g := fun b => l.decode (i,b) z.2 (y i b z.1)
  change hamming (fun _ : Unit => f) () g ≤ ∑ b, hamming (fun _ : Unit => f b) () (g b)
  simp only [hamming]
  have nn (b : B) : (0 : ℝ) ≤ if f b = g b then 0 else 1 := by split <;> norm_num
  split
  · exact sum_nonneg fun b _ => nn b
  · rename_i h
    obtain ⟨b,hb⟩ := Function.ne_iff.mp h
    simpa only [ite_eq_right hb] using single_le_sum (fun k _ => nn k) (mem_univ b)

def aggregate (z : Point (I × B)) : Point I := (z.1,fun i => ∑ b, z.2 (i,b))

theorem merge_region : region (listPoints (digits p x y a)) ⊆
    aggregate ⁻¹' region (listPoints (whole p x y a)) := by
  have hc : Continuous (aggregate (I := I) (B := B)) := by
    unfold aggregate
    fun_prop
  intro z hz
  refine hc.closure_preimage_subset _ (closure_mono ?_ hz)
  apply convexHull_min
  · rintro z ⟨_,⟨K,J,U,ik,ij,lj,iu,r,rfl⟩,hz⟩
    refine subset_convexHull ℝ _ ⟨_,⟨K,J,U,ik,ij,lj,iu,merge r,rfl⟩,
      (merge_cost p x y a r).trans hz.1,fun i => (merge_loss p x y a r i).trans ?_⟩
    exact sum_le_sum fun b _ => hz.2 (i,b)
  · intro u hu v hv c d hc hd h
    change aggregate (c • u + d • v) ∈ convexHull ℝ (upper (listPoints (whole p x y a)))
    have he : aggregate (c • u + d • v) = c • aggregate u + d • aggregate v := by
      refine Prod.ext rfl ?_
      funext i
      change ∑ b, (c * u.2 (i,b) + d * v.2 (i,b)) = c * _ + d * _
      simp only [aggregate,sum_add_distrib,mul_sum]
    rw [he]
    exact (convex_convexHull ℝ _) hu hv hc hd h

theorem merge_rate (d : I × B → ℝ) :
    L (whole p x y a) (fun i => ∑ b, d (i,b)) ≤ L (digits p x y a) d := by
  apply le_iInf
  intro r
  exact iInf_le_of_le (⟨r.val,merge_region p x y a r.property⟩ :
    {u : ℝ // (u,fun i => ∑ b, d (i,b)) ∈ region (listPoints (whole p x y a))}) le_rfl

end HB.Split
