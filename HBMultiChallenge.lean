module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.EReal.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.Instances.Real.Lemmas
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB
/-- Logarithm to base two. -/ abbrev lg := Real.logb ((2 : ℕ) : ℝ)
/-- Probability mass function on a finite sample space. -/
structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  total : ∑ ω, p ω = 1
section
variable {Ω X A B C V : Type} [Fintype Ω]
/-- Expectation. -/ def Law.mean (p : Law Ω) (f : Ω → ℝ) : ℝ := ∑ ω, p.p ω * f ω
/-- Probability of f = a. -/ def Law.mass (p : Law Ω) (f : Ω → A) (a : A) : ℝ := ∑ ω, if f ω = a then p.p ω else 0
/-- Shannon entropy in bits. -/ def H (p : Law Ω) (f : Ω → A) := p.mean fun ω => -lg (p.mass f (f ω))
/-- Conditional entropy of f given g. -/ def cond (p : Law Ω) (f : Ω → A) (g : Ω → B) := H p (fun ω => (f ω, g ω)) - H p g
/-- Conditional mutual information given h. -/ def cmi (p : Law Ω) (f : Ω → A) (g : Ω → B) (h : Ω → C) := cond p f h - cond p f (fun ω => (g ω, h ω))
/-- Unit loss for a wrong value of f. -/ def hamming (f : X → A) (x : X) (a : A) : ℝ := if f x = a then 0 else 1
theorem hamming_nonneg (f : X → A) (x : X) (a : A) : 0 ≤ hamming f x a := by sorry
theorem hamming_family_nonneg {I : Type} (g : I → X → A) : ∀ i x a, 0 ≤ hamming (g i) x a := fun i => hamming_nonneg (g i)
theorem Law.iid_total (p : Law Ω) (n : ℕ) : (∑ w : Fin n → Ω, ∏ i, p.p (w i)) = 1 := by sorry
/-- Product law of n independent samples. -/ def Law.iid (p : Law Ω) (n : ℕ) : Law (Fin n → Ω) := ⟨fun w => ∏ i, p.p (w i), fun w => prod_nonneg fun i _ => p.nonneg (w i), p.iid_total n⟩
theorem Law.extend_total (p : Law Ω) [Fintype V] (k : Ω → Law V) : (∑ w : Ω × V, p.p w.1 * (k w.1).p w.2) = 1 := by sorry
/-- Joint law after a conditional draw. -/ def Law.extend (p : Law Ω) [Fintype V] (k : Ω → Law V) : Law (Ω × V) := ⟨fun w => p.p w.1 * (k w.1).p w.2, fun w => mul_nonneg (p.nonneg w.1) ((k w.1).nonneg w.2), p.extend_total k⟩
variable (p : Law Ω)
theorem Law.mass_nn (f : Ω → A) (a : A) : 0 ≤ p.mass f a := by sorry
theorem Law.mass_total [Fintype A] (f : Ω → A) : ∑ a, p.mass f a = 1 := by sorry
/-- Distribution of f. -/ def Law.push [Fintype A] (f : Ω → A) : Law A := ⟨p.mass f, p.mass_nn f, p.mass_total f⟩
end
namespace Law
variable {I P : Type} [Fintype I] [DecidableEq I] [Fintype P]
theorem vector_total (p : I → Law P) : (∑ z : I → P, ∏ i, (p i).p (z i)) = 1 := by sorry
/-- Product of independent coordinate laws. -/ def vector (p : I → Law P) : Law (I → P) := ⟨fun z => ∏ i, (p i).p (z i), fun z => prod_nonneg fun i _ => (p i).nonneg (z i), vector_total p⟩
end Law
section
/-- Rate and distortion vector. -/ abbrev Point (I : Type) := ℝ × (I → ℝ)
/-- Coordinatewise upward hull. -/ def upper {I : Type} (G : Set (Point I)) := {z | ∃ w ∈ G, w ≤ z}
/-- Closed convex upward hull. -/ def region {I : Type} (G : Set (Point I)) := closure (convexHull ℝ (upper G))
/-- Infimum rate at d, with empty infimum +∞. -/ def boundary {I : Type} (G : Set (Point I)) (d : I → ℝ) : EReal := ⨅ r : {r : ℝ // (r, d) ∈ G}, (r.val : EReal)
/-- A source and side observations on one probability space, with a loss for each receiver. -/
structure Problem (I Ω X : Type) (Y A : I → Type) [Fintype Ω] where
  law : Law Ω
  x : Ω → X
  y : ∀ i, Ω → Y i
  loss : ∀ i, X → A i → ℝ
  nonneg : ∀ i x a, 0 ≤ loss i x a
/-- Deterministic encoder and local decoders for b letters and a single fixed-length bit string. -/
structure Block (I X : Type) (Y A : I → Type) (b : ℕ) where
  bits : ℕ
  encode : (Fin b → X) → Fin (2 ^ bits)
  decode : ∀ i, Fin (2 ^ bits) → (Fin b → Y i) → Fin b → A i
variable {I Ω X K J U W P : Type} {Y A : I → Type} [Fintype Ω] (s : Problem I Ω X Y A)
/-- Bits and expected losses per sample. -/ def blockPoint {b : ℕ} (c : Block I X Y A b) : Point I :=
  (c.bits / (b : ℝ), fun i => (s.law.iid b).mean (fun z => ∑ t, s.loss i (s.x (z t)) (c.decode i (c.encode (s.x ∘ z)) (s.y i ∘ z) t)) / b)
/-- Closure over positive block lengths and slack. -/ def operationalRegion : Set (Point I) := closure (upper {z | ∃ (b : ℕ), 0 < b ∧ ∃ c : Block I X Y A b, blockPoint s c = z})
/-- Operational rate at the specified budgets. -/ def Rstar := boundary (operationalRegion s)
/-- Values of the layers in T. -/ def view (u : J → K → U) (T : Finset J) (z : K) : T → U := fun j => u j z
/-- A joint kernel with nonempty targets. Each decoder sees just its received tuple and its side. -/
structure Layers (I X : Type) (Y A : I → Type) (K J U : Type) [Fintype K] [Fintype I] where
  kernel : X → Law K
  u : J → K → U
  recv : I → Finset J
  live : ∀ j, ∃ i, j ∈ recv i
  decode : ∀ i, K → Y i → A i
  localRule : ∀ i a b, view u (recv i) a = view u (recv i) b → decode i a = decode i b
/-- One common symbol and a private symbol for each receiver, with the corresponding decoder restriction. -/
structure Common (I X : Type) (Y A : I → Type) (K W P : Type) [Fintype K] where
  kernel : X → Law K
  w : K → W
  priv : I → K → P
  decode : ∀ i, K → Y i → A i
  localRule : ∀ i a b, w a = w b → priv i a = priv i b → decode i a = decode i b
variable [Fintype K] [Fintype I] [Nonempty I] [Fintype J] [LinearOrder J]
/-- Draw the latent variable conditional on the source alone. -/ def jointLaw (k : X → Law K) := s.law.extend (k ∘ s.x)
/-- Expected single-letter losses. -/ def errors (k : X → Law K) (d : ∀ i, K → Y i → A i) (i : I) : ℝ := (jointLaw s k).mean fun z => s.loss i (s.x z.1) (d i z.2 (s.y i z.1))
/-- Largest common information cost plus the sum of private costs. -/ def commonCost (a : Common I X Y A K W P) :=
  let q := jointLaw s a.kernel; let x := s.x ∘ (@Prod.fst Ω K)
  let y := fun i => s.y i ∘ (@Prod.fst Ω K); let w := a.w ∘ (@Prod.snd Ω K)
  univ.sup' univ_nonempty (fun i => cmi q x w (y i)) + ∑ i, cmi q x (a.priv i ∘ Prod.snd) (fun z => (w z, y i z))
/-- Generators over finite auxiliary alphabets. -/ def commonPoints : Set (Point I) := {z | ∃ (K W P : Type) (_ : Fintype K) (_ : Fintype W) (_ : Fintype P) (a : Common I X Y A K W P), (commonCost s a, errors s a.kernel a.decode) = z}
/-- Common-plus-private rate. -/ def C := boundary (region (commonPoints s))
/-- Earlier received indices. -/ def past (T : Finset J) (j : J) := T.filter (· < j)
/-- Layer entropy given earlier receptions and side information. -/ def term (a : Layers I X Y A K J U) (j : J) (i : I) := cond (jointLaw s a.kernel) (a.u j ∘ Prod.snd) (fun z => (view a.u (past (a.recv i) j) z.2, s.y i z.1))
omit [Fintype J] [Nonempty I] in
theorem Layers.targets (a : Layers I X Y A K J U) (j : J) : (univ.filter fun i => j ∈ a.recv i).Nonempty := by sorry
/-- Maximum over targets. -/ def charge (a : Layers I X Y A K J U) (j : J) := (univ.filter fun i => j ∈ a.recv i).sup' (a.targets j) (term s a j)
/-- Sum of charges less one joint conditional entropy. -/ def listCost (a : Layers I X Y A K J U) := (∑ j, charge s a j) - cond (jointLaw s a.kernel) (view a.u univ ∘ Prod.snd) (s.x ∘ Prod.fst)
/-- Generators over all finite ordered lists. -/ def listPoints : Set (Point I) := {z | ∃ (K J U : Type) (_ : Fintype K) (_ : Fintype J) (_ : LinearOrder J) (_ : Fintype U) (a : Layers I X Y A K J U),
    (listCost s a, errors s a.kernel a.decode) = z}
/-- Ordered-subset rate. -/ def L := boundary (region (listPoints s))
end
theorem uniform_total (A : Type) [Fintype A] [Nonempty A] : (∑ _ : A, (1 : ℝ) / Fintype.card A) = 1 := by sorry
/-- Uniform law on a nonempty alphabet. -/ def uniform (A : Type) [Fintype A] [Nonempty A] : Law A := ⟨fun _ => 1 / Fintype.card A, fun _ => div_nonneg zero_le_one (Nat.cast_nonneg (Fintype.card A)), uniform_total A⟩
/-- A length-l word. -/ abbrev Word (E : Type) (l : ℕ) := Fin l → E
/-- Observe q and request q after r. -/ def reversed {E I A : Type} [Fintype E] [Nonempty E] (r : E ≃ E) (q : I → E → A) : Problem I E E (fun _ => A) (fun _ => A) :=
  ⟨uniform E, id, q, fun i => hamming (q i ∘ r), hamming_family_nonneg (fun i => q i ∘ r)⟩
/-- Product of two laws. -/ def independent {X S : Type} [Fintype X] [Fintype S] (p : Law X) (r : Law S) := p.extend (fun _ => r)
/-- Replacement probability per side and sample. -/ def eta : ℝ := 1 / ((2 : ℕ) : ℝ)^192
/-- No draw or one uniform symbol. -/ def replMass (Y : Type) [Fintype Y] (y : Option Y) : ℝ := match y with | none => 1 - eta | some _ => eta / Fintype.card Y
theorem replMass_nn (Y : Type) [Fintype Y] (y : Option Y) : 0 ≤ replMass Y y := by sorry
theorem replMass_total (Y : Type) [Fintype Y] [Nonempty Y] : ∑ y, replMass Y y = 1 := by sorry
/-- Law of one optional replacement. -/ def repl (Y : Type) [Fintype Y] [Nonempty Y] : Law (Option Y) := ⟨replMass Y, replMass_nn Y, replMass_total Y⟩
/-- One optional replacement per side. -/ abbrev Seed (Y : Type) := Option Y × Option Y
/-- Independent replacement draws. -/ def seeds (Y : Type) [Fintype Y] [Nonempty Y] := independent (repl Y) (repl Y)
section
variable {U J : Type} [Fintype U] [Fintype J]
/-- Success indicator for a pair of prediction tables. -/ def matrix (L : U → J → J → U → Prop) (f : U → J) (g : J → U) (u : U) (j : J) : ℝ := if L u j (f u) (g j) then 1 else 0
/-- Bilinear form of the success matrix. -/ def form (L : U → J → J → U → Prop) (f : U → J) (g : J → U) (x : U → ℝ) (y : J → ℝ) := ∑ u, ∑ j, x u * y j * matrix L f g u j
/-- A real vector of Euclidean norm one. -/ def unitVec {I : Type} [Fintype I] (x : I → ℝ) := ∑ i, x i ^ 2 = 1
/-- Bilinear values over tables and unit vectors. -/ def values (L : U → J → J → U → Prop) := {r : ℝ | ∃ f g x y, unitVec x ∧ unitVec y ∧ r = form L f g x y}
/-- Supremum over all these values. -/ def rho (L : U → J → J → U → Prop) : ℝ := sSup (values L)
end
namespace Converse
variable {X Y S : Type} [Fintype X] [Nonempty X] [Fintype Y] [Fintype S] (y a : Bool → X → Y)
/-- Uniform source with deterministic sides and function losses. -/ def source : Problem Bool X X (fun _ => Y) (fun _ => Y) := ⟨uniform X, id, y, fun i => hamming (a i), hamming_family_nonneg a⟩
variable (r : Law S) (f : Bool → Y → S → Y)
/-- Use an independent seed to change only the observations. -/ def noisy : Problem Bool (X × S) X (fun _ => Y) (fun _ => Y) := ⟨independent (uniform X) r, Prod.fst, fun i z => f i (y i z.1) z.2, fun i => hamming (a i), hamming_family_nonneg a⟩
variable [Nonempty Y]
/-- Select a receiver’s replacement. -/ def pick (i : Bool) : Seed Y → Option Y := if i then Prod.snd else Prod.fst
/-- Use the original observation unless a new symbol is drawn. -/ def perturbed := noisy y a (seeds Y) (fun i u t => (pick i t).getD u)
end Converse
namespace Converse
variable {E N : Type} [Fintype E] [Nonempty E] [Fintype N] [Nonempty N] (q a : Bool → E → N) (Q : Bool → Bool → E → N)
/-- Tag and question in the given orientation. -/ def obs (i : Bool) (x : Bool × E) := (x.1, Q i x.1 x.2)
/-- Opposite tag and corresponding question. -/ def ans (i : Bool) (x : Bool × E) := (!x.1, Q i (!x.1) x.2)
/-- Fix the tag of a question family. -/ def orient (t : Bool) (i : Bool) := Q i t
/-- Eight binary digits. -/ abbrev Octet := Fin 8 → Bool
/-- The two observations and two requested values occur together. -/ def relation (u v b c : N) := ∃ z, q false z = u ∧ q true z = v ∧ a false z = b ∧ a true z = c
/-- Their joint values determine the record. -/ def identifies := Function.Injective (fun z => ((q false z, q true z), (a false z, a true z)))
theorem tagged_bounds (Q : Bool → Bool → E → N) (m : Fintype.card E = 2^30) (size : Fintype.card N = 256) (h : ∀ t, identifies (orient Q t) (orient Q (!t)))
    (hn : ∀ t, rho (relation (orient Q t) (orient Q (!t))) ≤ 128 / (6/5)) (d : Bool → ℝ) (hd : 0 ≤ d) (hc : ∀ i, d i ≤ 1/2^12) :
    let s := source (obs Q) (ans Q); let t := perturbed (obs Q) (ans Q)
    Rstar s d ≤ (15 : ℝ) ∧ ((lg (6/5) : ℝ) : EReal) ≤ L s 0 - Rstar s 0 ∧ ((23/100 : ℝ) : EReal) < L s d - Rstar s d ∧ Rstar t (fun _ => 1/2^12) ≤ ((15+1/2^10 : ℝ) : EReal) ∧
    ((23/100 : ℝ) : EReal) < L t (fun _ => 1/2^12) - Rstar t (fun _ => 1/2^12) := by sorry
end Converse
open Converse
namespace Split
variable {I B Ω X Y A : Type} [Fintype Ω] [Fintype I] [Fintype B] (p : Law Ω) (x : Ω → X) (y : I → B → Ω → Y) (a : I → B → X → A) [Fintype Y]
/-- One receiver for each coordinate. -/ def digits : Problem (I × B) Ω X (fun _ => Y) (fun _ => A) := ⟨p, x, fun i => y i.1 i.2, fun i => hamming (a i.1 i.2), hamming_family_nonneg (fun i : I × B => a i.1 i.2)⟩
/-- Group the coordinates of each receiver. -/ def whole : Problem I Ω X (fun _ => B → Y) (fun _ => B → A) := ⟨p, x, fun i o b => y i b o, fun i => hamming (fun z b => a i b z), hamming_family_nonneg (fun i z b => a i b z)⟩
theorem merge_rate (d : I × B → ℝ) : L (whole p x y a) (fun i => ∑ b, d (i, b)) ≤ L (digits p x y a) d := by sorry
end Split
namespace Grid
/-- Two ordered pairs of symbols. -/ abbrev Rec (N : Type) := (N × N) × (N × N)
variable {N : Type} [Fintype N]
/-- Exchange pairs if the flag is true. -/ def turn (t : Bool) (x : Rec N) := if t then x.swap else x
/-- Spectral bounds for the symmetric and tagged constructions. -/ def rhoBound (u : Bool) : ℝ := ((128 : ℕ) : ℝ) / (if u then ((40 : ℕ) : ℝ) / ((39 : ℕ) : ℝ) else ((6 : ℕ) : ℝ) / ((5 : ℕ) : ℝ))
/-- Size, symmetry and spectral bounds for every oriented subrelation. -/ def Good (u : Bool) (s : Finset (Rec N)) := #s = 2^30 ∧ (∀ x ∈ s, turn u x ∈ s) ∧ ∀ (t : Bool) (L : N → N → N → N → Prop),
    (∀ i j a b, L i j a b → turn t ((i, j), (a, b)) ∈ s) → rho L ≤ rhoBound u
theorem exact_relation (u : Bool) (size : Fintype.card N = 256) : ∃ s : Finset (Rec N), Good u s := by sorry
/-- The selected receiver’s observed symbol. -/ def pairQ (s : Finset (Rec N)) (i t : Bool) (z : ↥s) : N := if i then (turn t z.val).1.2 else (turn t z.val).1.1
/-- Exchange the two pairs of a record. -/ def reverse (s : Finset (Rec N)) (good : Good true s) : ↥s ≃ ↥s where
  toFun z := ⟨z.val.swap, good.2.1 _ z.property⟩; invFun z := ⟨z.val.swap, good.2.1 _ z.property⟩
  left_inv _ := rfl; right_inv _ := rfl
theorem binary_relation (s : Finset (Rec N)) (good : Good true s) :
    let q := orient (pairQ s) false; let r := reverse s good
    Function.Involutive r ∧ identifies q (fun i => q i ∘ r) ∧ rho (relation q (fun i => q i ∘ r)) ≤ 128/(40/39) := by sorry
theorem pair_witness : ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (Q : Bool → Bool → E → Octet), Fintype.card (Bool × E) = 2^31 ∧ Fintype.card (Bool × Octet) = 512 ∧
    (∀ x (v : Bool → Bool × Octet), ∃ z, 0 < (perturbed (obs Q) (ans Q)).law.p z ∧ (perturbed (obs Q) (ans Q)).x z = x ∧ ∀ i, (perturbed (obs Q) (ans Q)).y i z = v i) ∧
    ∀ (d : Bool → ℝ), 0 ≤ d → (∀ i, d i ≤ 1/2^12) →
    let s := source (obs Q) (ans Q); let t := perturbed (obs Q) (ans Q)
    Rstar s d ≤ (15 : ℝ) ∧ ((lg (6/5) : ℝ) : EReal) ≤ L s 0 - Rstar s 0 ∧ ((23/100 : ℝ) : EReal) < L s d - Rstar s d ∧ Rstar t (fun _ => 1/2^12) ≤ ((15+1/2^10 : ℝ) : EReal) ∧
    ((23/100 : ℝ) : EReal) < L t (fun _ => 1/2^12) - Rstar t (fun _ => 1/2^12) := by sorry
theorem binary_witness : ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (q : Bool → E → Octet) (r : E ≃ E), Fintype.card E = 2^30 ∧ Function.Involutive r ∧
    let s := reversed r (fun i : Bool × Fin 8 => fun z => q i.1 z i.2); let d := fun _ : Bool × Fin 8 => (1 : ℝ)/2^16
    Rstar s d ≤ ((15+1/2^10 : ℝ) : EReal) ∧ ((1/100 : ℝ) : EReal) < L s d - Rstar s d := by sorry
end Grid
namespace Family
/-- Each loss tests a function of the source. -/ def hammingDemand {Ω I X A : Type} {Y : I → Type} [Fintype Ω] (s : Problem I Ω X Y (fun _ => A)) := ∀ i, ∃ f : X → A, s.loss i = hamming f
/-- All observations factor through the source. -/ def deterministic {Ω I X A : Type} {Y : I → Type} [Fintype Ω] (s : Problem I Ω X Y (fun _ => A)) := ∀ i, ∃ f : X → Y i, ∀ o, s.y i o = f (s.x o)
/-- Every source and side tuple has positive probability. -/ def full {Ω I X A : Type} {Y : I → Type} [Fintype Ω] (s : Problem I Ω X Y (fun _ => A)) := ∀ x (y : ∀ i, Y i), ∃ o, 0 < s.law.p o ∧ s.x o = x ∧ ∀ i, s.y i o = y i
section
variable {Ω I X Y A Z : Type} [Fintype Ω] [Fintype X] [fy : Fintype Y] (s : Problem I Ω X (fun _ => Y) (fun _ => A))
/-- Independent copies with disjoint receivers. -/ def copies (n : ℕ) : Problem (Fin n × I) (Word Ω n) (Word X n) (fun _ => Y) (fun _ => A) := ⟨s.law.iid n, fun w => s.x ∘ w, fun i w => s.y i.2 (w i.1),
    fun i x => s.loss i.2 (x i.1), fun i x => s.nonneg i.2 (x i.1)⟩
variable (E F : Type) [Fintype F] [Nonempty F] (i₀ : I) (copy : Y → Z) (v : A)
/-- Original or additional side alphabet. -/ def side (I E Y Z : Type) : I ⊕ E → Type := Sum.elim (fun _ => Y) (fun _ => Z)
/-- Both kinds of side alphabet are finite. -/ instance sideFinite [fz : Fintype Z] (i : I ⊕ E) : Fintype (side I E Y Z i) := Sum.rec (motive := fun j => Fintype (side I E Y Z j)) (fun _ => fy) (fun _ => fz) i
/-- Append independent randomness and receivers with constant demand v. -/
def pad : Problem (I ⊕ E) (Ω × F) (X × F) (side I E Y Z) (fun _ => A) where
  law := s.law.extend (fun _ => uniform F)
  x z := (s.x z.1, z.2)
  y := fun i z => match i with | .inl j => s.y j z.1 | .inr _ => copy (s.y i₀ z.1)
  loss := Sum.elim (fun j x => s.loss j x.1) (fun _ => hamming (fun _ => v))
  nonneg := fun i x a => match i with | .inl j => s.nonneg j x.1 a | .inr _ => hamming_nonneg (fun _ : X × F => v) x a
end
section
variable {Ω I X Y A Z : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Nonempty Y] [Fintype I] [Nonempty I]
  (s : Problem I Ω X (fun _ => Y) (fun _ => A)) (F : Type) [Fintype F] [Nonempty F] (copy : Y → Z) (v : A)
/-- Copy and receiver, or a padding index. -/ abbrev Index (I : Type) (n c : ℕ) := (Fin n × I) ⊕ Fin c
/-- Pad n independent copies with c more receivers. -/ def many (n c : ℕ) [NeZero n] := pad (copies s n) (Fin c) F (0, Classical.arbitrary I) copy v
end
/-- Tagged octet. -/ abbrev Letter := Bool × Octet
/-- Independent padding bits. -/ abbrev Extra (c : ℕ) := Fin c → Bool
/-- Operational upper bound and comparative gaps for n pairs. -/ def bounds {Ω X A : Type} [Fintype Ω] {n c : ℕ} [NeZero n] {Y : Index Bool n c → Type} (s : Problem (Index Bool n c) Ω X Y (fun _ => A)) (d : Index Bool n c → ℝ) :=
  Rstar s d ≤ ((n * (((15 : ℕ) : ℝ) + 1 / ((2 : ℕ) : ℝ)^10) + c : ℝ) : EReal) ∧ L s d - Rstar s d ≤ C s d - Rstar s d ∧ ((n * (((23 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) : ℝ) : EReal) < L s d - Rstar s d
theorem theorem_one (k : ℕ) (hk : 2 ≤ k) : ∃ (n c : ℕ) (_ : NeZero n) (E : Type) (_ : Fintype E) (_ : Nonempty E) (Q : Bool → Bool → E → Octet),
    let s := source (obs Q) (ans Q); let t := perturbed (obs Q) (ans Q)
    let u := many s (Extra c) (fun _ => ()) (false, fun _ => false) n c; let w := many t (Extra c) (fun _ => ()) (false, fun _ => false) n c
    n = k/2 ∧ c = k - 2*n ∧ Fintype.card (Index Bool n c) = k ∧ Fintype.card (Word (Bool × E) n × Extra c) = 2^(31*n+c) ∧
    (∀ i : Index Bool n c, Fintype.card (side (Fin n × Bool) (Fin c) Letter Unit i) ≤ 512) ∧
    hammingDemand u ∧ deterministic u ∧ hammingDemand w ∧ full w ∧
    (∀ d : Index Bool n c → ℝ, 0 ≤ d → (∀ i, d i ≤ 1/2^12) → bounds u d) ∧
    ((n*lg (6/5) : ℝ) : EReal) ≤ L u 0 - Rstar u 0 ∧ bounds w (fun _ => 1/2^12) := by sorry
/-- Two sets of eight bit positions. -/ abbrev Bits := Bool × Fin 8
theorem theorem_two (k : ℕ) (hk : 16 ≤ k) : ∃ (n c : ℕ) (_ : NeZero n) (E : Type) (_ : Fintype E) (_ : Nonempty E) (q : Bool → E → Octet) (r : E ≃ E),
    let s := reversed r (fun i : Bits => fun z => q i.1 z i.2); let t := many s Unit id false n c
    let d := fun _ : Index Bits n c => (1 : ℝ)/2^16
    n = k/16 ∧ c = k%16 ∧ Fintype.card (Index Bits n c) = k ∧ Fintype.card (Word E n × Unit) = 2^(30*(k/16)) ∧
    (∀ i : Index Bits n c, Fintype.card (side (Fin n × Bits) (Fin c) Bool Bool i) = 2) ∧ hammingDemand t ∧ deterministic t ∧
    (((k/16:ℕ) * (1/100) : ℝ) : EReal) < L t d - Rstar t d := by sorry
/-- Finite function demands, side cap B, finite operational rate and gap above M. -/ def witness {I : Type} [Fintype I] (d : I → ℝ) (B M : ℝ) := ∃ (Ω X A : Type) (Y : I → Type) (_ : Fintype Ω) (_ : Fintype X) (_ : Fintype A)
    (_ : ∀ i, Fintype (Y i)) (s : Problem I Ω X Y (fun _ => A)), hammingDemand s ∧ (∀ i, (Fintype.card (Y i):ℝ) ≤ B) ∧ Rstar s d < ⊤ ∧ (M:EReal) < L s d - Rstar s d
theorem unbounded {I : Type} [Fintype I] (d : I → ℝ) (hd : 0 ≤ d) (i j : I) (ne : i ≠ j) (hi : d i < 1) (hj : d j < 1) (M : ℝ) : ∃ B, witness d B M := by sorry
theorem polynomial_family (D : ℝ) (hD : 0 ≤ D) (lt : D < 1) : ∃ b : ℕ, ∀ k : ℕ, 2 ≤ k → witness (fun _ : Fin k => D) ((k:ℝ)^b) ((k/2:ℕ)*(lg k+1)) := by sorry
theorem orders (D : ℝ) (hD : 0 ≤ D) (lt : D < 1) : (∃ B : ℕ, ∀ k : ℕ, 2 ≤ k → witness (fun _ : Fin k => D) B (k/3:ℝ)) ∧ (∃ b : ℕ, ∀ k : ℕ, 2 ≤ k → witness (fun _ : Fin k => D) ((k:ℝ)^b)
      ((k:ℝ)*lg k/3)) := by sorry
variable {Ω X I : Type} {Y A : I → Type} [Fintype Ω] [Fintype X] [Fintype I] [Nonempty I] [∀ i, Fintype (Y i)] (s : Problem I Ω X Y A)
theorem envelope (d : I → ℝ) (B : ℝ) (h : ∀ i, (Fintype.card (Y i):ℝ) ≤ B) : L s d - Rstar s d ≤ C s d - Rstar s d ∧ C s d - Rstar s d ≤ ((Fintype.card I * lg B : ℝ):EReal) := by sorry
theorem polynomial_upper (d : I → ℝ) (b : ℕ) (h : ∀ i, Fintype.card (Y i) ≤ Fintype.card I ^ b) : C s d - Rstar s d ≤ ((b * (Fintype.card I:ℝ) * lg (Fintype.card I):ℝ):EReal) := by sorry
theorem theorem_three [∀ i, Fintype (A i)] (a : ∀ i, X → A i) (h : ∀ i, s.loss i = hamming (a i)) (d : I → ℝ) (hd : 0 ≤ d) :
    ((∀ i j, d i < 1 → d j < 1 → i = j) → C s d = L s d ∧ L s d = Rstar s d) ∧
    (∀ i j, i ≠ j → d i < 1 → d j < 1 → ∀ M : ℝ, ∃ B, witness d B M) ∧
    (∀ D : ℝ, 0 ≤ D → D < 1 → ∃ b : ℕ, ∀ k : ℕ, 2 ≤ k → witness (fun _ : Fin k => D) ((k:ℝ)^b) ((k/2:ℕ)*(lg k+1))) := by sorry
end Family
section
variable {I Ω X : Type} {Y A : I → Type} [Fintype Ω] [Fintype X] [Fintype I] [Nonempty I] [∀ i, Fintype (Y i)] (s : Problem I Ω X Y A)
/-- Sum of side alphabet logarithms. -/ def sideBudget (Y : I → Type) [∀ i, Fintype (Y i)] := ∑ i, lg (Fintype.card (Y i))
theorem side_ceiling (d : I → ℝ) : C s d - Rstar s d ≤ (sideBudget Y : EReal) := by sorry
end
section
variable {Ω X I : Type} {Y A : I → Type} [Fintype Ω] [Fintype X] [Fintype I] [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] (s : Problem I Ω X Y A)
theorem list_achievable : region (listPoints s) ⊆ operationalRegion s := by sorry
variable [Nonempty I]
theorem proposition_four : listPoints s ⊆ operationalRegion s ∧ ∀ d, Rstar s d ≤ L s d ∧ L s d ≤ C s d := by sorry
theorem few_active (a : ∀ i, X → A i) (h : ∀ i, s.loss i = hamming (a i)) (d : I → ℝ) (hd : ∀ i j, d i < 1 → d j < 1 → i = j) : C s d = L s d ∧ L s d = Rstar s d := by sorry
theorem constant_sides (d : I → ℝ) (h : ∀ i, Fintype.card (Y i) ≤ 1) : C s d = L s d ∧ L s d = Rstar s d := by sorry
end
section
variable {I Ω X : Type} {Y A : I → Type} [Fintype Ω] [Fintype X] [∀ i, Fintype (Y i)] [Fintype I] [Nonempty I] (s : Problem I Ω X Y A)
theorem common_inclusion : commonPoints s ⊆ listPoints s := by sorry
theorem list_le_common (d : I → ℝ) : L s d ≤ C s d := by sorry
theorem pair_identity {S B : Bool → Type} [∀ i, Fintype (S i)] (t : Problem Bool Ω X S B) (d : Bool → ℝ) : L t d = C t d := by sorry
theorem small_group (h : Fintype.card I ≤ 2) (d : I → ℝ) : L s d = C s d := by sorry
end
namespace Groups
variable {I B Ω X R : Type} {Y A : I → Type} [Fintype Ω] [∀ i, Fintype (Y i)] (s : Problem I Ω X Y A)
/-- The marginal side channel depends only on the chosen source coordinate. -/ def LocalSide (t : X → R) (i : I) := ∃ ch : R → Law (Y i), ∀ f : X → Y i → ℝ, s.law.mean (fun o => f (s.x o) (s.y i o)) = s.law.mean (fun o => (ch (t (s.x o))).mean (f (s.x o)))
/-- Receivers whose losses and marginal side channels factor through one source coordinate. -/
structure Group (B R : Type) where
  index : B → I
  part : X → R
  cost : ∀ b, R → A (index b) → ℝ
  positive : ∀ b r v, 0 ≤ cost b r v
  localLoss : ∀ b x v, s.loss (index b) x v = cost b (part x) v
  localSide : ∀ b, LocalSide s part (index b)
variable {s} (g : Group s B R)
/-- Restriction to this receiver group. -/ def Group.problem : Problem B Ω R (fun i => Y (g.index i)) (fun i => A (g.index i)) := ⟨s.law, g.part ∘ s.x, fun b => s.y (g.index b), g.cost, g.positive⟩
end Groups
variable {I Ω X : Type} {Y A : I → Type} [Fintype Ω] (s : Problem I Ω X Y A)
/-- Single-auxiliary costs for receiver i. -/ def individualPoints (i : I) : Set (Point I) := {z | ∃ (K U : Type) (_ : Fintype K) (_ : Fintype U) (k : X → Law K) (u : K → U) (d : ∀ j, K → Y j → A j),
    (∀ j a b, u a = u b → d j a = d j b) ∧ (cmi (jointLaw s k) (s.x ∘ Prod.fst) (u ∘ Prod.snd) (s.y i ∘ Prod.fst), errors s k d) = z}
/-- Single-receiver rate for i. -/ def individual (i : I) := boundary (region (individualPoints s i))
variable [Fintype I] [Nonempty I]
theorem singleton (i : I) (h : ∀ j, j = i) (d : I → ℝ) : C s d = individual s i d := by sorry
/-- Individual rate for one, C otherwise. -/ def localRate (d : I → ℝ) := if Fintype.card I = 1 then individual s (Classical.arbitrary I) d else C s d
namespace Groups
variable {G R : Type} [Fintype G] [LinearOrder G] [∀ i, Fintype (Y i)] [Fintype X] [Fintype R] {s : Problem I Ω X Y A} {B : G → Type} [∀ g, Fintype (B g)] (parts : ∀ g, Group s (B g) R)
/-- The source coordinates have their product law. -/ def independentParts := s.law.push (fun o g => (parts g).problem.x o) = Law.vector (fun g => s.law.push (parts g).problem.x)
omit [Fintype I] [Nonempty I] [Fintype X] [∀ g, Fintype (B g)] in
theorem independent_entropy (recover : ∀ o t, s.x o = s.x t ↔ ∀ g, (parts g).problem.x o = (parts g).problem.x t) (ind : independentParts parts) :
    H s.law s.x = ∑ g, H s.law (parts g).problem.x := by sorry
omit [Nonempty I] in
theorem theorem_five [∀ g, Nonempty (B g)] (e : Sigma B ≃ I) (he : ∀ g b, e ⟨g, b⟩ = (parts g).index b)
    (recover : ∀ o t, s.x o = s.x t ↔ ∀ g, (parts g).problem.x o = (parts g).problem.x t) (ind : independentParts parts) (size : ∀ g, Fintype.card (B g) ≤ 2) (d : I → ℝ) :
    Rstar s d = ∑ g, Rstar (parts g).problem (fun b => d ((parts g).index b)) ∧
    L s d = ∑ g, localRate (parts g).problem (fun b => d ((parts g).index b)) := by sorry
end Groups
end HB
namespace HB.Groups
section
variable {I G X Ω R : Type} {Y A : I → Type} [Fintype Ω] [∀ i, Fintype (Y i)] [Fintype G] {s : Problem I Ω X Y A} {B : G → Type} (parts : ∀ g, Group s (B g) R)
  [Fintype X] [Fintype R] [LinearOrder G] [∀ g, Fintype (B g)] (recover : ∀ o t, s.x o = s.x t ↔ ∀ g, (parts g).problem.x o = (parts g).problem.x t)
  (indep : H s.law s.x = ∑ g, H s.law (parts g).problem.x)
include recover indep
theorem operational_sum (e : Sigma B ≃ I) (he : ∀ g b, e ⟨g, b⟩ = (parts g).index b) (d : I → ℝ) : Rstar s d = ∑ g, Rstar (parts g).problem (fun b => d ((parts g).index b)) := by sorry
end
variable {I G X Ω R : Type} {Y A : I → Type} [Fintype Ω] [∀ i, Fintype (Y i)] [Fintype I] [Fintype G] [LinearOrder G] {s : Problem I Ω X Y A} {B : G → Type} [∀ g, Fintype (B g)]
  (parts : ∀ g, Group s (B g) R) [Fintype X] [Fintype R] (e : Sigma B ≃ I) (he : ∀ g b, e ⟨g, b⟩ = (parts g).index b)
include he
theorem list_direct_sum [∀ g, Nonempty (B g)] (recover : ∀ o t, s.x o = s.x t ↔ ∀ g, (parts g).problem.x o = (parts g).problem.x t)
    (indep : H s.law s.x = ∑ g, H s.law (parts g).problem.x) (d : I → ℝ) : L s d = ∑ g, L (parts g).problem (fun b => d ((parts g).index b)) := by sorry
end HB.Groups
