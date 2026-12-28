module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace HB

abbrev lg := Real.logb ((2 : ℕ) : ℝ)

structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  total : ∑ ω, p ω = 1

variable {Ω A B C : Type} [Fintype Ω]

def Law.mean (p : Law Ω) (f : Ω → ℝ) : ℝ := ∑ ω, p.p ω * f ω

open scoped Classical in
def Law.mass (p : Law Ω) (f : Ω → A) (a : A) : ℝ :=
  ∑ ω, if f ω = a then p.p ω else 0

def H (p : Law Ω) (f : Ω → A) := p.mean fun ω => -lg (p.mass f (f ω))

def cond (p : Law Ω) (f : Ω → A) (g : Ω → B) :=
  H p (fun ω => (f ω, g ω)) - H p g

def cmi (p : Law Ω) (f : Ω → A) (g : Ω → B) (h : Ω → C) :=
  cond p f h - cond p f (fun ω => (g ω, h ω))

end HB
