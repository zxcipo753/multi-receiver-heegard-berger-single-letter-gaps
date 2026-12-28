module
public import HB.OperationalSum

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB
variable {I Ω X : Type} {Y A : I → Type} [Fintype Ω]
  (s : Problem I Ω X Y A)

/-- A single auxiliary can be generated as a function of a finite random seed
drawn conditionally on the source. The decoder must factor through that auxiliary. -/
def individualPoints (i : I) : Set (Point I) :=
  {z | ∃ (K U : Type) (_ : Fintype K) (_ : Fintype U)
    (k : X → Law K) (u : K → U) (d : ∀ j, K → Y j → A j),
    (∀ j a b, u a = u b → d j a = d j b) ∧
    (cmi (jointLaw s k) (s.x ∘ Prod.fst) (u ∘ Prod.snd) (s.y i ∘ Prod.fst),
      errors s k d) = z}

def individual (i : I) := boundary (region (individualPoints s i))

variable [Fintype I] [Nonempty I]

theorem singleton (i : I) (h : ∀ j, j = i) (d : I → ℝ) :
    C s d = individual s i d := by
  have cost {K W P : Type} [Fintype K] (a : Common I X Y A K W P) :
      commonCost s a = cmi (jointLaw s a.kernel) (s.x ∘ Prod.fst)
        (fun z => (a.w z.2,a.priv i z.2)) (s.y i ∘ Prod.fst) := by
    have sup (f : I → ℝ) : univ.sup' univ_nonempty f = f i :=
      le_antisymm (sup'_le _ _ fun j _ => (congrArg f (h j)).le) (le_sup' _ (mem_univ i))
    unfold commonCost
    dsimp only
    rw [sup,sum_eq_single i (fun j _ hj => (hj (h j)).elim) (by simp)]
    simp only [cmi,Function.comp_apply,sub_add_sub_cancel]
    refine congrArg₂ (· - ·) rfl ?_
    apply cond_congr _ (fun _ _ => Iff.rfl)
    intros; simp [and_assoc,and_left_comm,and_comm]
  have eq : commonPoints s = individualPoints s i := by
    apply Set.Subset.antisymm
    · rintro _ ⟨K,W,P,ik,iw,ip,a,rfl⟩
      refine ⟨K,W × P,ik,inferInstance,a.kernel,fun k => (a.w k,a.priv i k),a.decode,?_,?_⟩
      · intro j b c e
        rw [h j]
        exact a.localRule i b c (Prod.mk.inj e).1 (Prod.mk.inj e).2
      · exact Prod.ext (cost a).symm rfl
    · rintro _ ⟨K,U,ik,iu,k,u,f,hf,rfl⟩
      let a : Common I X Y A K U Unit :=
        ⟨k,u,fun _ _ => (),f,fun j b c e _ => hf j b c e⟩
      refine ⟨K,U,Unit,ik,iu,inferInstance,a,Prod.ext ?_ rfl⟩
      rw [cost]
      refine congrArg₂ (· - ·) rfl ?_
      apply cond_congr _ (fun _ _ => Iff.rfl)
      intros; simp [a]
  unfold C individual
  rw [eq]

def localRate (d : I → ℝ) :=
  if Fintype.card I = 1 then individual s (Classical.arbitrary I) d else C s d

theorem localRate_eq (d : I → ℝ) : localRate s d = C s d := by
  unfold localRate
  split
  · rename_i h
    obtain ⟨a,ha⟩ := Fintype.card_eq_one_iff.mp h
    exact (singleton s _ (fun j => (ha j).trans (ha _).symm) d).symm
  · rfl

namespace Groups
variable {G R : Type} [Fintype G] [LinearOrder G] [∀ i, Fintype (Y i)]
  [Fintype X] [Fintype R] {s : Problem I Ω X Y A} {B : G → Type}
  [∀ g, Fintype (B g)] (parts : ∀ g, Group s (B g) R)

def independentParts :=
  s.law.push (fun o g => (parts g).problem.x o) =
    Law.vector (fun g => s.law.push (parts g).problem.x)

omit [Fintype I] [Nonempty I] [Fintype X] [∀ g, Fintype (B g)] in
theorem independent_entropy
    (recover : ∀ o t, s.x o = s.x t ↔ ∀ g, (parts g).problem.x o = (parts g).problem.x t)
    (ind : independentParts parts) :
    H s.law s.x = ∑ g, H s.law (parts g).problem.x := by
  have lift {D : Type} [Fintype D] (f : Ω → D) : H s.law f = H (s.law.push f) id := by
    rw [Law.entropy_id,Law.push_mean]
    rfl
  have he : H s.law s.x = H s.law (fun o g => (parts g).problem.x o) := by
    apply H_congr; intro o t; rw [funext_iff]; exact recover o t
  unfold independentParts at ind
  rw [he,lift,ind,Law.vector_entropy]
  exact sum_congr rfl fun g _ => (lift _).symm

omit [Nonempty I] in
theorem theorem_five [∀ g, Nonempty (B g)] (e : Sigma B ≃ I)
    (he : ∀ g b, e ⟨g,b⟩ = (parts g).index b)
    (recover : ∀ o t, s.x o = s.x t ↔ ∀ g, (parts g).problem.x o = (parts g).problem.x t)
    (ind : independentParts parts) (size : ∀ g, Fintype.card (B g) ≤ 2) (d : I → ℝ) :
    Rstar s d = ∑ g, Rstar (parts g).problem (fun b => d ((parts g).index b)) ∧
    L s d = ∑ g, localRate (parts g).problem (fun b => d ((parts g).index b)) := by
  have h := independent_entropy parts recover ind
  refine ⟨operational_sum parts recover h e he d,?_⟩
  simp only [localRate_eq]
  exact direct_sum parts e he recover h size d

end Groups
end HB
