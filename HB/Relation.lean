module
public import HB.Orbit
public import HB.Binary
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Grid

open Converse
variable {N : Type} [Fintype N]

/-- The two spectral thresholds, independent of the parameters used to prove them. -/
def rhoBound (u : Bool) : ℝ :=
  ((128 : ℕ) : ℝ) / (if u then ((40 : ℕ) : ℝ) / ((39 : ℕ) : ℝ) else ((6 : ℕ) : ℝ) / ((5 : ℕ) : ℝ))

theorem rhoBound_eq (u : Bool) : rhoBound u = (param u).T := by
  cases u <;> rfl

def Good (u : Bool) (s : Finset (Rec N)) :=
  #s = 2^30 ∧ (∀ x ∈ s, turn u x ∈ s) ∧
  ∀ (t : Bool) (L : N → N → N → N → Prop),
    (∀ i j a b, L i j a b → turn t ((i,j),(a,b)) ∈ s) → rho L ≤ rhoBound u

theorem exact_relation (u : Bool) (size : Fintype.card N = 256) :
    ∃ s : Finset (Rec N), Good u s := by
  obtain ⟨d,h⟩ := select (param u) size (key u) (fun z k => by
    exact le_trans (card_le_card (by intro i hi; simp only [mem_filter] at hi ⊢; exact hi)) (count u z k))
  obtain ⟨c,hc⟩ := largest size (d ∘ label u)
  have closed : ∀ x ∈ univ.filter (fun x : Rec N => (d ∘ label u) x = c),
      turn u x ∈ univ.filter (fun x => (d ∘ label u) x = c) := by
    intro x hx
    have eq : label u (turn u x) = label u x := by
      unfold label
      rw [twice,pair_comm]
    exact mem_filter.mpr ⟨mem_univ _,by rw [Function.comp_apply,eq]; exact (mem_filter.mp hx).2⟩
  obtain ⟨s,hs,n,cl⟩ := trim _ (twice u) _ _ closed hc
  refine ⟨s,n,cl,?_⟩
  intro t L hl
  rw [rhoBound_eq]
  have nz : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  let v := Classical.arbitrary N
  let a := fun i : N => if i = v then (1:ℝ) else 0
  have ha : unitVec a := by simp [unitVec,a,ite_pow]
  refine csSup_le ⟨_,(fun _ => v),(fun _ => v),a,a,ha,ha,rfl⟩ ?_
  rintro _ ⟨f,g,x,y,hx,hy,rfl⟩
  let z : Test N := (c,t,f,g)
  refine le_trans ?_ (h z x y hx hy)
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases e : L i j (f i) (g j)
  · have he : d (key u z (i,j)) = c := (mem_filter.mp (hs (hl _ _ _ _ e))).2
    simp only [matrix,e,draw,hit,he,show z.1 = c from rfl,↓reduceIte,mul_one]
    rw [← abs_mul]
    exact le_abs_self _
  · simp only [matrix,e,↓reduceIte,mul_zero,draw,hit]
    split <;> positivity

def pairQ (s : Finset (Rec N)) (i t : Bool) (z : ↥s) : N :=
  if i then (turn t z.val).1.2 else (turn t z.val).1.1

omit [Fintype N] in
theorem records (s : Finset (Rec N)) (t : Bool) (z : ↥s) :
    turn t ((pairQ s false t z,pairQ s true t z),
      (pairQ s false (!t) z,pairQ s true (!t) z)) = z.val := by cases t <;> rfl

theorem tagged_relation (s : Finset (Rec N)) (good : Good false s) (t : Bool) :
    identifies (orient (pairQ s) t) (orient (pairQ s) (!t)) ∧
    rho (relation (orient (pairQ s) t) (orient (pairQ s) (!t))) ≤ 128/(6/5) := by
  constructor
  · intro z w h
    exact Subtype.ext (((records s t z).symm.trans (congrArg (turn t) h)).trans (records s t w))
  · apply good.2.2 t
    rintro _ _ _ _ ⟨z,rfl,rfl,rfl,rfl⟩
    unfold orient
    rw [records]
    exact z.property

def reverse (s : Finset (Rec N)) (good : Good true s) : ↥s ≃ ↥s where
  toFun z := ⟨z.val.swap,good.2.1 _ z.property⟩
  invFun z := ⟨z.val.swap,good.2.1 _ z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem binary_relation (s : Finset (Rec N)) (good : Good true s) :
    let q := orient (pairQ s) false
    let r := reverse s good
    Function.Involutive r ∧ identifies q (fun i => q i ∘ r) ∧
      rho (relation q (fun i => q i ∘ r)) ≤ 128/(40/39) := by
  intro q r
  refine ⟨fun _ => rfl,fun a b h => Subtype.ext h,?_⟩
  apply good.2.2 false
  rintro _ _ _ _ ⟨z,rfl,rfl,rfl,rfl⟩
  exact z.property
end HB.Grid
