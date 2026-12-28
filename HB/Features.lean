module
public import HB.Scaling
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Family
open Groups Function

def hammingDemand {Ω I X A : Type} {Y : I → Type} [Fintype Ω]
    (s : Problem I Ω X Y (fun _ => A)) :=
  ∀ i, ∃ f : X → A, s.loss i = hamming f

def deterministic {Ω I X A : Type} {Y : I → Type} [Fintype Ω]
    (s : Problem I Ω X Y (fun _ => A)) :=
  ∀ i, ∃ f : X → Y i, ∀ o, s.y i o = f (s.x o)

def full {Ω I X A : Type} {Y : I → Type} [Fintype Ω]
    (s : Problem I Ω X Y (fun _ => A)) :=
  ∀ x (y : ∀ i, Y i), ∃ o, 0 < s.law.p o ∧ s.x o = x ∧ ∀ i, s.y i o = y i

variable {Ω I X Y A Z : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype I] [Nonempty I] (s : Problem I Ω X (fun _ => Y) (fun _ => A))
    {n c : ℕ} [NeZero n] (F : Type) [Fintype F] [Nonempty F] (copy : Y → Z) (v : A)

omit [Fintype X] [Fintype Y] [Nonempty Y] [Fintype I] in
theorem demand_many (n c : ℕ) [NeZero n] (h : hammingDemand s) :
    hammingDemand (many s F copy v n c) := by
  rintro (⟨g,i⟩|e)
  · obtain ⟨f,hf⟩ := h i
    refine ⟨fun x => f (x.1 g),?_⟩
    funext x a
    exact congrFun (congrFun hf (x.1 g)) a
  · exact ⟨fun _ => v,rfl⟩

omit [Fintype X] [Fintype Y] [Nonempty Y] [Fintype I] in
theorem det_many (n c : ℕ) [NeZero n] (h : deterministic s) :
    deterministic (many s F copy v n c) := by
  rintro (⟨g,i⟩|e)
  · obtain ⟨f,hf⟩ := h i
    exact ⟨fun x => f (x.1 g),fun o => hf (o.1 g)⟩
  · obtain ⟨f,hf⟩ := h (Classical.arbitrary I)
    exact ⟨fun x => copy (f (x.1 0)),fun o => congrArg copy (hf (o.1 0))⟩

omit [Fintype X] [Fintype Y] [Nonempty Y] [Fintype I] in
theorem full_many (n c : ℕ) [NeZero n] (h : full s) :
    full (many s F (fun _ => ()) v n c) := by
  rintro ⟨x,r⟩ y
  choose w hw hx hy using fun g => h (x g) (fun i => y (.inl (g,i)))
  refine ⟨(w,r),?_,Prod.ext (funext hx) rfl,?_⟩
  · change 0 < (∏ i, s.law.p (w i)) * (1 / (Fintype.card F:ℝ))
    exact mul_pos (prod_pos fun i _ => hw i) (by positivity)
  · rintro (⟨g,i⟩|e)
    · exact hy g i
    · rfl

omit [Nonempty F] in
theorem size_many (n : ℕ) (t u : ℕ) (hs : Fintype.card X = 2^t) (hf : Fintype.card F = 2^u) :
    Fintype.card (Word X n × F) = 2^(t*n+u) := by
  rw [Fintype.card_prod,show Fintype.card (Word X n) = _ from Fintype.card_fun,
    Fintype.card_fin,hs,hf,pow_add,pow_mul]

end HB.Family
