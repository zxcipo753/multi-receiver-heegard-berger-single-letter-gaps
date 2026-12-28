module
public import HB.Pad
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Family
open Groups Function

variable {Ω I X Y A Z K J U : Type} [Fintype Ω] [Fintype X] [Fintype Y]
  (s : Problem I Ω X (fun _ => Y) (fun _ => A)) (E F : Type) [Fintype F] [Nonempty F]
  (i₀ : I) (copy : Y → Z) (v : A)

variable [Fintype I] [Fintype E] [Fintype Z]
def restrictPt (p : Point (I ⊕ E)) : Point I := (p.1,fun i => p.2 (.inl i))

theorem pad_list (d : I ⊕ E → ℝ) : L s (d ∘ Sum.inl) ≤ L (pad s E F i₀ copy v) d := by
  let t := pad s E F i₀ copy v
  have h : region (listPoints t) ⊆ restrictPt E ⁻¹' region (listPoints s) := by
    have hc : Continuous (restrictPt (I := I) E) := by unfold restrictPt; fun_prop
    intro z hz
    refine hc.closure_preimage_subset _ (closure_mono ?_ hz)
    apply convexHull_min
    · rintro z ⟨_,⟨K,J,U,ik,ij,lj,iu,l,rfl⟩,hz⟩
      refine subset_convexHull ℝ _ ⟨_,⟨K,J,U,ik,ij,lj,iu,strip E F i₀ l,rfl⟩,
        (strip_cost s E F i₀ copy v l).trans hz.1,fun i => le_trans ?_ (hz.2 (.inl i))⟩
      exact (strip_mean s E F i₀ copy v l
        (fun o k => s.loss i (s.x o) (l.decode (.inl i) k (s.y i o)))).le
    · intro u hu w hw a b ha hb hab
      exact (convex_convexHull ℝ _) hu hw ha hb hab
  apply le_iInf
  intro r
  exact iInf_le_of_le (⟨r.val,h r.property⟩ :
    {x : ℝ // (x,d ∘ Sum.inl) ∈ region (listPoints s)}) le_rfl


def padCode {b : ℕ} (c : Block I X (fun _ => Y) (fun _ => A) b) :
    Block (I ⊕ E) (X × F) (side I E Y Z) (fun _ => A) b where
  bits := c.bits
  encode z := c.encode (Prod.fst ∘ z)
  decode i := match i with
    | .inl j => c.decode j
    | .inr _ => fun _ _ _ => v

omit [Fintype I] [Fintype E] [Fintype Z] [Fintype Y] [Fintype X] in
theorem pad_rate (d : I ⊕ E → ℝ) (hd : 0 ≤ d) :
    Rstar (pad s E F i₀ copy v) d ≤ Rstar s (d ∘ Sum.inl) := by
  let t := pad s E F i₀ copy v
  let f := fun z : Point I => (z.1,Sum.elim z.2 (fun e => d (.inr e)))
  have hc : Continuous f := by
    apply Continuous.prodMk continuous_fst
    apply continuous_pi
    rintro (i|e) <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  have e : t.law.push Prod.fst = s.law := by
    have he : (t.law.push Prod.fst).p = s.law.p := by
      funext o
      change t.law.mass Prod.fst o = _
      rw [Law.mass_test]
      unfold t pad
      simp only [extend_mean]
      simp [Law.mean,Law.total, mul_ite]
    generalize t.law.push Prod.fst = a at *
    generalize s.law = q at *
    cases a; cases q; congr
  have h : operationalRegion s ⊆ f ⁻¹' operationalRegion t := by
    refine closure_minimal ?_ (IsClosed.preimage hc isClosed_closure)
    rintro z ⟨_,⟨b,hb,c,rfl⟩,hz⟩
    refine subset_closure ⟨_,⟨b,hb,padCode (Z := Z) E F v c,rfl⟩,hz.1,?_⟩
    rintro (i|a)
    · let k := fun w : Word Ω b => ∑ t, s.loss i (s.x (w t))
        (c.decode i (c.encode (s.x ∘ w)) (s.y i ∘ w) t)
      have ht := t.law.iid_expect Prod.fst k
      rw [e] at ht
      exact (congrArg (fun x : ℝ => x / b) ht).le.trans (hz.2 i)
    · change (t.law.iid b).mean (fun w => ∑ _ : Fin b,
        hamming (fun _ : Unit => v) () v) / b ≤ d (.inr a)
      simpa [hamming] using (hd (.inr a))
  apply le_iInf
  intro r
  have he : f (r.val,d ∘ Sum.inl) = (r.val,d) := by
    refine Prod.ext rfl ?_
    funext i; cases i <;> rfl
  have hr : f (r.val,d ∘ Sum.inl) ∈ operationalRegion t := h r.property
  rw [he] at hr
  exact iInf_le_of_le (⟨_,hr⟩ : {x : ℝ // (x,d) ∈ operationalRegion t}) le_rfl

end HB.Family
