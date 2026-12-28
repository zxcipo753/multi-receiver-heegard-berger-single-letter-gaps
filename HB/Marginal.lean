module
public import HB.Allocation

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB
namespace Groups

variable {I B Ω X R K : Type} {Y A : I → Type} [Fintype Ω] [∀ i, Fintype (Y i)]
  (s : Problem I Ω X Y A)

/-- The side marginal factors through the indicated component of the source. -/
def LocalSide (t : X → R) (i : I) :=
  ∃ ch : R → Law (Y i), ∀ f : X → Y i → ℝ,
    s.law.mean (fun o => f (s.x o) (s.y i o)) =
    s.law.mean (fun o => (ch (t (s.x o))).mean (f (s.x o)))

structure Group (B R : Type) where
  index : B → I
  part : X → R
  cost : ∀ b, R → A (index b) → ℝ
  positive : ∀ b r v, 0 ≤ cost b r v
  localLoss : ∀ b x v, s.loss (index b) x v = cost b (part x) v
  localSide : ∀ b, LocalSide s part (index b)

variable {s} (g : Group s B R)

def Group.problem : Problem B Ω R (fun i => Y (g.index i)) (fun i => A (g.index i)) :=
  ⟨s.law,g.part ∘ s.x,fun b => s.y (g.index b),g.cost,g.positive⟩

variable [Fintype K] [Nonempty K] (k : X → Law K)

def Group.marginal := (jointLaw s k).given (@Prod.snd Ω K) (g.problem.x ∘ Prod.fst)

omit [Nonempty K] in
theorem integrateSide (t : X → R) (i : I) (ch : R → Law (Y i))
    (h : ∀ f : X → Y i → ℝ, s.law.mean (fun o => f (s.x o) (s.y i o)) =
      s.law.mean (fun o => (ch (t (s.x o))).mean (f (s.x o))))
    (f : R → K → Y i → ℝ) :
    (jointLaw s k).mean (fun z => f (t (s.x z.1)) z.2 (s.y i z.1)) =
    (jointLaw s k).mean (fun z => (ch (t (s.x z.1))).mean (f (t (s.x z.1)) z.2)) := by
  unfold jointLaw
  rw [extend_mean,extend_mean]
  refine (h (fun x y => (k x).mean (fun z => f (t x) z y))).trans ?_
  apply Law.mean_congr
  intro o _
  simp only [Law.mean,mul_sum,Function.comp_apply]
  rw [sum_comm]
  apply sum_congr rfl; intro z _
  apply sum_congr rfl; intros; ring

theorem Group.project [Fintype R] (b : B) (f : R → K → Y (g.index b) → ℝ) :
    (jointLaw g.problem (g.marginal k)).mean
      (fun z => f (g.problem.x z.1) z.2 (g.problem.y b z.1)) =
    (jointLaw s k).mean (fun z => f (g.problem.x z.1) z.2 (s.y (g.index b) z.1)) := by
  obtain ⟨ch,h⟩ := g.localSide b
  have hl : ∀ F : R → Y (g.index b) → ℝ,
      g.problem.law.mean (fun o => F (g.problem.x o) (g.problem.y b o)) =
      g.problem.law.mean (fun o => (ch (g.problem.x o)).mean (F (g.problem.x o))) :=
    fun F => h (fun x => F (g.part x))
  refine (integrateSide (s := g.problem) (g.marginal k) id b ch hl f).trans ?_
  refine Eq.trans ?_ (integrateSide (s := s) k g.part (g.index b) ch h f).symm
  let F := fun r z => (ch r).mean (f r z)
  refine Eq.trans ?_ ((jointLaw s k).tower Prod.snd (g.problem.x ∘ Prod.fst) F)
  unfold jointLaw
  rw [extend_mean,extend_mean]
  exact s.law.mean_congr fun i _ => (Law.mean_const (k (s.x i))
    ((g.marginal k (g.problem.x i)).mean (F (g.problem.x i)))).symm

end Groups
end HB
