module
public import HB.TheoremFive
public import HB.Achievability
public import HB.Witness
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Family
open Groups Function

variable {Ω I X Y A : Type} [Fintype Ω] [Fintype Y] [Fintype X]
  (s : Problem I Ω X (fun _ => Y) (fun _ => A)) {n : ℕ}

def copies (n : ℕ) : Problem (Fin n × I) (Word Ω n) (Word X n) (fun _ => Y) (fun _ => A) :=
  ⟨s.law.iid n,fun w => s.x ∘ w,fun i w => s.y i.2 (w i.1),
    fun i x => s.loss i.2 (x i.1),fun i x => s.nonneg i.2 (x i.1)⟩

variable [Nonempty Y] (g : Fin n)

theorem local_copy (i : I) : LocalSide (copies s n) (fun x => x g) (g,i) := by
  let ch := s.law.given (s.y i) s.x
  refine ⟨ch,fun f => ?_⟩
  change (s.law.iid n).mean (fun w => f (s.x ∘ w) (s.y i (w g))) =
    (s.law.iid n).mean (fun w => (ch (s.x (w g))).mean (f (s.x ∘ w)))
  rw [← iid_update s.law g,← iid_update s.law g
    (fun w => (ch (s.x (w g))).mean (f (s.x ∘ w)))]
  rw [Law.mean_comm s.law,Law.mean_comm s.law]
  apply Law.mean_congr
  intro w _
  have e (o : Ω) : s.x ∘ update w g o = update (s.x ∘ w) g (s.x o) := by
    funext j; by_cases h : j = g <;> simp [h]
  simp only [e,update_self]
  exact (s.law.tower (s.y i) s.x (fun x => f (update (s.x ∘ w) g x))).symm

def group : Group (copies s n) I X :=
  ⟨fun i => (g,i),fun x => x g,s.loss,s.nonneg,by intros; rfl,local_copy s g⟩

variable [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem marginalList (d : I → ℝ) : L s d ≤ L (group s g).problem d := by
  apply boundary_anti
  apply region_mono
  rintro _ ⟨K,J,U,ik,ij,lj,iu,l,rfl⟩
  have eq (f : Ω → K → ℝ) :
      (jointLaw s l.kernel).mean (fun z => f z.1 z.2) =
      (jointLaw (group s g).problem l.kernel).mean (fun z => f (z.1 g) z.2) := by
    unfold jointLaw
    rw [extend_mean,extend_mean]
    exact (s.law.iid_one (fun o => (l.kernel (s.x o)).mean (f o)) g).symm
  refine ⟨_,⟨K,J,U,ik,ij,lj,iu,l,rfl⟩,sub_le_sub (sum_le_sum ?_) ?_,fun i =>
    (eq (fun o k => s.loss i (s.x o) (l.decode i k (s.y i o)))).le⟩
  · intro j _
    apply Layers.charge_le
    intro i hi
    refine le_trans ?_ (l.le_charge (group s g).problem j i hi)
    exact (Law.same_cond _ _ _ _ _ _ (fun f => eq fun o k =>
      f (l.u j k) (view l.u (past (l.recv i) j) k,s.y i o))).le
  · exact (Law.same_cond _ _ _ _ _ _ (fun f => eq fun o k =>
      f (view l.u univ k) (s.x o))).ge

omit [Fintype I] [Nonempty I] in
theorem marginalCode (d : I → ℝ) : Rstar (group s g).problem d ≤ Rstar s d := by
  have e : (s.law.iid n).push (fun w => w g) = s.law := by
    have h : ((s.law.iid n).push (fun w => w g)).p = s.law.p := by
      funext o
      change (s.law.iid n).mass (fun w => w g) o = _
      rw [Law.mass_test]
      refine (s.law.iid_one (fun z => if z = o then 1 else 0) g).trans ?_
      simp [Law.mean]
    generalize (s.law.iid n).push (fun w => w g) = a at *
    generalize s.law = v at *
    cases a; cases v; congr
  apply boundary_anti
  apply closure_mono
  rintro z ⟨_,⟨b,hb,c,rfl⟩,le⟩
  refine ⟨_,⟨b,hb,c,rfl⟩,le.1,fun i => le_trans ?_ (le.2 i)⟩
  let f := fun w : Word Ω b => ∑ t, s.loss i (s.x (w t))
      (c.decode i (c.encode (s.x ∘ w)) (s.y i ∘ w) t)
  have he := (s.law.iid n).iid_expect (fun w => w g) f
  rw [e] at he
  exact (congrArg (fun r : ℝ => r / b) he).le

theorem copies_bounds (d : Fin n × I → ℝ) :
    Rstar (copies s n) d ≤ ∑ g, Rstar s (fun i => d (g,i)) ∧
    (∑ g, L s (fun i => d (g,i))) ≤ L (copies s n) d := by
  let e : (Σ _ : Fin n, I) ≃ Fin n × I :=
    ⟨fun z => (z.1,z.2),fun z => ⟨z.1,z.2⟩,fun _ => rfl,fun _ => rfl⟩
  have he : H (copies s n).law (copies s n).x =
      ∑ g : Fin n, H (copies s n).law (group s g).problem.x := by
    refine (iid_H s.law s.x n).trans ?_
    exact sum_congr rfl fun j _ => Law.same_H _ _ _ _ fun f =>
      (s.law.iid_one (fun o => f (s.x o)) j).symm
  refine ⟨(operational_upper (group s) e (fun _ _ => rfl) d).trans
    (sum_le_sum fun j _ => marginalCode s j _),?_⟩
  exact (sum_le_sum fun j _ => marginalList s j _).trans
    (direct_lower (group s) (fun i => ⟨i.1,i.2,rfl⟩) (fun _ _ => funext_iff) he d)

end HB.Family
