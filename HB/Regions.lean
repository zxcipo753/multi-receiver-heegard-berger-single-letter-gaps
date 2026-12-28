module
public import HB.Private
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB

abbrev Point (I : Type) := ℝ × (I → ℝ)

def upper {I : Type} (G : Set (Point I)) := {z | ∃ w ∈ G, w ≤ z}

def region {I : Type} (G : Set (Point I)) := closure (convexHull ℝ (upper G))

def boundary {I : Type} (G : Set (Point I)) (d : I → ℝ) : EReal :=
  ⨅ r : {r : ℝ // (r,d) ∈ G}, (r.val : EReal)

theorem region_mono {I : Type} {F G : Set (Point I)}
    (h : ∀ z ∈ F, ∃ w ∈ G, w ≤ z) : region F ⊆ region G := by
  apply closure_mono
  apply convexHull_mono
  rintro z ⟨w,hw,le⟩
  obtain ⟨v,hv,lt⟩ := h w hw
  exact ⟨v,hv,lt.trans le⟩

theorem boundary_anti {I : Type} {F G : Set (Point I)} (h : F ⊆ G) (d : I → ℝ) :
    boundary G d ≤ boundary F d := by
  apply le_iInf
  intro r
  exact iInf_le_of_le (⟨r.val,h r.property⟩ : {r : ℝ // (r,d) ∈ G}) le_rfl

structure Problem (I Ω X : Type) (Y A : I → Type) [Fintype Ω] where
  law : Law Ω
  x : Ω → X
  y : ∀ i, Ω → Y i
  loss : ∀ i, X → A i → ℝ
  nonneg : ∀ i x a, 0 ≤ loss i x a

structure Block (I X : Type) (Y A : I → Type) (b : ℕ) where
  bits : ℕ
  encode : (Fin b → X) → Fin (2 ^ bits)
  decode : ∀ i, Fin (2 ^ bits) → (Fin b → Y i) → Fin b → A i

variable {I Ω X K J U W P : Type} {Y A : I → Type} [Fintype Ω]
  (s : Problem I Ω X Y A)

def blockPoint {b : ℕ} (c : Block I X Y A b) : Point I :=
  (c.bits / (b : ℝ), fun i => (s.law.iid b).mean (fun z =>
    ∑ t, s.loss i (s.x (z t)) (c.decode i (c.encode (s.x ∘ z)) (s.y i ∘ z) t)) / b)

def operationalRegion : Set (Point I) := closure (upper
  {z | ∃ (b : ℕ), 0 < b ∧ ∃ c : Block I X Y A b, blockPoint s c = z})

def Rstar := boundary (operationalRegion s)

def view (u : J → K → U) (T : Finset J) (z : K) : T → U := fun j => u j z

/-- The decoder is written on the latent alphabet, with a factorization condition
    identifying all inputs with the same received tuple. -/
structure Layers (I X : Type) (Y A : I → Type) (K J U : Type) [Fintype K] [Fintype I] where
  kernel : X → Law K
  u : J → K → U
  recv : I → Finset J
  live : ∀ j, ∃ i, j ∈ recv i
  decode : ∀ i, K → Y i → A i
  localRule : ∀ i a b, view u (recv i) a = view u (recv i) b → decode i a = decode i b

structure Common (I X : Type) (Y A : I → Type) (K W P : Type) [Fintype K] where
  kernel : X → Law K
  w : K → W
  priv : I → K → P
  decode : ∀ i, K → Y i → A i
  localRule : ∀ i a b, w a = w b → priv i a = priv i b → decode i a = decode i b

variable [Fintype K]
def jointLaw (k : X → Law K) := s.law.extend (k ∘ s.x)

def errors (k : X → Law K) (d : ∀ i, K → Y i → A i) (i : I) : ℝ :=
  (jointLaw s k).mean fun z => s.loss i (s.x z.1) (d i z.2 (s.y i z.1))

variable [Fintype I] [Nonempty I]
def commonCost (a : Common I X Y A K W P) :=
  let q := jointLaw s a.kernel
  let x := s.x ∘ (@Prod.fst Ω K)
  let y := fun i => s.y i ∘ (@Prod.fst Ω K)
  let w := a.w ∘ (@Prod.snd Ω K)
  univ.sup' univ_nonempty (fun i => cmi q x w (y i)) +
    ∑ i, cmi q x (a.priv i ∘ Prod.snd) (fun z => (w z,y i z))

def commonPoints : Set (Point I) := {z | ∃ (K W P : Type) (_ : Fintype K) (_ : Fintype W)
    (_ : Fintype P) (a : Common I X Y A K W P),
    (commonCost s a, errors s a.kernel a.decode) = z}

def C := boundary (region (commonPoints s))

variable [Fintype J] [LinearOrder J]

def past (T : Finset J) (j : J) := T.filter (· < j)

def term (a : Layers I X Y A K J U) (j : J) (i : I) :=
  cond (jointLaw s a.kernel) (a.u j ∘ Prod.snd)
    (fun z => (view a.u (past (a.recv i) j) z.2, s.y i z.1))

omit [Fintype J] [Nonempty I] in
theorem Layers.targets (a : Layers I X Y A K J U) (j : J) :
    (univ.filter fun i => j ∈ a.recv i).Nonempty := by
  obtain ⟨i,h⟩ := a.live j
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩

def charge (a : Layers I X Y A K J U) (j : J) :=
  (univ.filter fun i => j ∈ a.recv i).sup' (a.targets j) (term s a j)

def listCost (a : Layers I X Y A K J U) :=
  (∑ j, charge s a j) - cond (jointLaw s a.kernel)
    (view a.u univ ∘ Prod.snd) (s.x ∘ Prod.fst)

def listPoints : Set (Point I) := {z | ∃ (K J U : Type) (_ : Fintype K) (_ : Fintype J)
    (_ : LinearOrder J) (_ : Fintype U) (a : Layers I X Y A K J U),
    (listCost s a, errors s a.kernel a.decode) = z}

def L := boundary (region (listPoints s))

end HB
