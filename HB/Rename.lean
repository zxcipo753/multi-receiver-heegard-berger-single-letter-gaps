module
public import HB.Features
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Family
open Groups Function

variable {I R Ω X A : Type} {Y : I → Type} [Fintype Ω]
  (s : Problem I Ω X Y (fun _ => A)) (f : R → I)

def rename : Problem R Ω X (Y ∘ f) (fun _ => A) :=
  ⟨s.law,s.x,fun j => s.y (f j),fun j => s.loss (f j),fun j => s.nonneg (f j)⟩

theorem renameDemand (h : hammingDemand s) : hammingDemand (rename s f) := fun i => h (f i)

def pull (p : Point I) : Point R := (p.1,p.2 ∘ f)

theorem continuous_pull : Continuous (pull f) := by
  apply Continuous.prodMk continuous_fst
  exact continuous_pi fun i => (continuous_apply (f i)).comp continuous_snd

theorem rename_code (d : I → ℝ) : Rstar (rename s f) (d ∘ f) ≤ Rstar s d := by
  have h : operationalRegion s ⊆ pull f ⁻¹' operationalRegion (rename s f) := by
    refine closure_minimal ?_ (IsClosed.preimage (continuous_pull f) isClosed_closure)
    rintro z ⟨_,⟨b,hb,c,rfl⟩,hz⟩
    exact subset_closure ⟨_,⟨b,hb,⟨c.bits,c.encode,fun j => c.decode (f j)⟩,rfl⟩,
      hz.1,fun i => hz.2 (f i)⟩
  apply le_iInf
  intro r
  exact iInf_le_of_le (⟨r.val,h r.property⟩ :
    {x : ℝ // (x,d ∘ f) ∈ operationalRegion (rename s f)}) le_rfl

variable [Fintype I] [Fintype R]

theorem rename_list (hf : Surjective f) (d : I → ℝ) : L (rename s f) (d ∘ f) ≤ L s d := by
  have h : region (listPoints s) ⊆ pull f ⁻¹' region (listPoints (rename s f)) := by
    intro z hz
    refine (continuous_pull f).closure_preimage_subset _ (closure_mono ?_ hz)
    apply convexHull_min
    · rintro z ⟨_,⟨K,J,U,ik,ij,lj,iu,l,rfl⟩,hz⟩
      let a : Layers R X (Y ∘ f) (fun _ => A) K J U :=
        ⟨l.kernel,l.u,l.recv ∘ f,fun j => by
          obtain ⟨i,hi⟩ := l.live j
          obtain ⟨r,rfl⟩ := hf i
          exact ⟨r,hi⟩,fun r => l.decode (f r),fun r => l.localRule (f r)⟩
      refine subset_convexHull ℝ _ ⟨_,⟨K,J,U,ik,ij,lj,iu,a,rfl⟩,
        le_trans ?_ hz.1,fun i => hz.2 (f i)⟩
      exact sub_le_sub (sum_le_sum fun j _ => Layers.charge_le _ _ _ _ fun i hi =>
        l.le_charge s j (f i) hi) le_rfl
    · intro u hu w hw a b ha hb hab
      exact (convex_convexHull ℝ _) hu hw ha hb hab
  apply le_iInf
  intro r
  exact iInf_le_of_le (⟨r.val,h r.property⟩ :
    {x : ℝ // (x,d ∘ f) ∈ region (listPoints (rename s f))}) le_rfl

theorem rename_gap (e : R ≃ I) (d : R → ℝ) :
    L s (d ∘ e.symm) - Rstar s (d ∘ e.symm) ≤ L (rename s e) d - Rstar (rename s e) d := by
  apply EReal.sub_le_sub
  · refine le_trans ?_ (rename_list (rename s e) e.symm e.symm.surjective d)
    have h (g : I → I) (hg : g = id) : L s (d ∘ e.symm) ≤ L (rename s g) (d ∘ e.symm) := by
      subst g; exact le_rfl
    exact h (e ∘ e.symm) (funext e.apply_symm_apply)
  · have h := rename_code s e (d ∘ e.symm)
    rwa [show (d ∘ e.symm) ∘ e = d by funext r; simp] at h

end HB.Family
