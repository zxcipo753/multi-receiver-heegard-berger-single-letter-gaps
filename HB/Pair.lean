module
public import HB.Rules

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB

variable {Ω K X Y U V : Type} [Fintype Ω] [Fintype K] [Fintype X] [Fintype Y]
theorem markov_simple (p : Law Ω) (x : Ω → X) (y : Ω → Y) (k : X → Law K) (u : K → U) :
    let q := p.extend (k ∘ x)
    cmi q (x ∘ Prod.fst) (u ∘ Prod.snd) (y ∘ Prod.fst) =
    cond q (u ∘ Prod.snd) (y ∘ Prod.fst) - cond q (u ∘ Prod.snd) (x ∘ Prod.fst) := by
  intro q
  refine Eq.trans ?_ ((markov p x y k u (fun _ => ())).trans ?_)
  · unfold cmi
    congr 1 <;> apply cond_congr _ (fun _ _ => Iff.rfl) <;> intros <;> simp
  · congr 1 <;> apply cond_congr _ (fun _ _ => Iff.rfl) <;> intros <;> simp

namespace Layers
variable {I J : Type} {S A : I → Type} [Fintype I] [Fintype J] [LinearOrder J]
  (s : Problem I Ω X S A) (a : Layers I X S A K J U)

def readAt (t : Finset J) : Ω × K → (t → U) := view a.u t ∘ Prod.snd

omit [Fintype Ω] [Fintype X] [Fintype J] [LinearOrder J] in
theorem read_eq (t : Finset J) (i j : Ω × K) :
    a.readAt t i = a.readAt t j ↔ ∀ l ∈ t, a.u l i.2 = a.u l j.2 :=
  view_eq _ _ _ _

omit [Fintype X] [Fintype J] in
theorem pay [Fintype U] [∀ i, Fintype (S i)] (i : I) (t b : Finset J)
    (ht : t ⊆ a.recv i) (hb : a.recv i ⊆ b ∪ t) :
    cond (jointLaw s a.kernel) (a.readAt t) (fun z => (a.readAt b z,s.y i z.1)) ≤
      ∑ j ∈ t, charge s a j := by
  let u := fun j => a.u j ∘ (@Prod.snd Ω K)
  refine (chain _ u t _).le.trans ?_
  apply sum_le_sum
  intro j hj
  refine le_trans ?_ (le_sup' (term s a j) (mem_filter.mpr ⟨mem_univ _,ht hj⟩))
  apply refine_cond
  intro c d h
  simp only [Prod.mk.injEq, read_eq, view_eq, past, mem_filter,u,Function.comp_apply] at h ⊢
  refine ⟨fun l hl => ?_,h.2.2⟩
  rcases mem_union.mp (hb hl.1) with he|he
  · exact h.2.1 l he
  · exact h.1 l ⟨he,hl.2⟩

omit [Fintype X] [Fintype J] in
theorem fullPay (i : I) :
    cond (jointLaw s a.kernel) (a.readAt (a.recv i)) (s.y i ∘ Prod.fst) ≤
      ∑ j ∈ a.recv i, charge s a j := by
  let u := fun j => a.u j ∘ (@Prod.snd Ω K)
  refine (chain _ u (a.recv i) _).le.trans ?_
  exact sum_le_sum fun j hj =>
    le_sup' (term s a j) (mem_filter.mpr ⟨mem_univ _,hj⟩)

omit [Fintype X] [Fintype J] in
theorem charge_le (j : J) (v : ℝ) (h : ∀ i, j ∈ a.recv i → term s a j i ≤ v) :
    charge s a j ≤ v :=
  sup'_le _ _ fun i hi => h i (mem_filter.mp hi).2

omit [Fintype X] [Fintype J] in
theorem le_charge (j : J) (i : I) (h : j ∈ a.recv i) :
    term s a j i ≤ charge s a j :=
  le_sup' _ (mem_filter.mpr ⟨mem_univ i,h⟩)

end Layers

namespace Pair
variable {J : Type} {S A : Bool → Type} [Fintype J] [LinearOrder J]
  (s : Problem Bool Ω X S A) (a : Layers Bool X S A K J U)

def shared := a.recv true ∩ a.recv false
def onlyFor (i : Bool) := a.recv i \ shared a

def privateView (i : Bool) (k : K) (j : J) :=
  if j ∈ onlyFor a i then some (a.u j k) else none

omit [Fintype X] [Fintype J] in
theorem private_eq (i : Bool) (c d : K) :
    privateView a i c = privateView a i d ↔ view a.u (onlyFor a i) c = view a.u (onlyFor a i) d := by
  rw [view_eq]
  constructor
  · intro h j hj
    simpa [privateView,hj] using congrFun h j
  · intro h
    funext j
    by_cases hj : j ∈ onlyFor a i <;> simp [privateView,hj,h]

def bundle : Common Bool X S A K (↥(shared a) → U) (J → Option U) where
  kernel := a.kernel
  w := view a.u (shared a)
  priv := privateView a
  decode := a.decode
  localRule := by
    intro i c d h g
    apply a.localRule
    rw [view_eq] at h ⊢
    rw [private_eq,view_eq] at g
    intro j hj
    by_cases he : j ∈ shared a
    · exact h _ he
    · exact g _ (mem_sdiff.mpr ⟨hj,he⟩)


variable [Fintype U] [∀ i, Fintype (S i)]

def firstCharge (i : Bool) :=
  cmi (jointLaw s a.kernel) (s.x ∘ Prod.fst) (a.readAt (shared a)) (s.y i ∘ Prod.fst)

def extra (i : Bool) := cmi (jointLaw s a.kernel) (s.x ∘ Prod.fst)
  (privateView a i ∘ Prod.snd) (fun z => (a.readAt (shared a) z,s.y i z.1))

def tailH {D : Type} (v : Ω → D) (i : Bool) := cond (jointLaw s a.kernel)
    (a.readAt (onlyFor a i)) (fun z => (a.readAt (shared a) z,v z.1))

omit [Fintype U] [Fintype J] in
theorem extra_eq (i : Bool) : extra s a i = tailH s a (s.y i) i - tailH s a s.x i := by
  refine Eq.trans (markov s.law s.x (s.y i) a.kernel (privateView a i)
    (view a.u (shared a))) ?_
  apply congrArg₂ (· - ·) <;>
    exact cond_congr _ (fun z t => private_eq a i z.2 t.2) (fun _ _ => Iff.rfl)

omit [Fintype U] [Fintype X] [∀ i, Fintype (S i)] [Fintype J] in
theorem union_eq (i : Bool) : shared a ∪ onlyFor a i = a.recv i := by
  cases i <;> ext j <;> simp [shared,onlyFor] <;> tauto

omit [Fintype U] [Fintype X] [∀ i, Fintype (S i)] [Fintype J] in
theorem part {D : Type} (v : Ω → D) (i : Bool) :
    cond (jointLaw s a.kernel) (a.readAt (a.recv i)) (v ∘ Prod.fst) =
    cond (jointLaw s a.kernel) (a.readAt (shared a)) (v ∘ Prod.fst) + tailH s a v i := by
  have e := split_view (jointLaw s a.kernel) (fun j => a.u j ∘ Prod.snd)
    (shared a) (onlyFor a i) (v ∘ Prod.fst)
  rw [union_eq] at e
  exact e

omit [Fintype X] [∀ i, Fintype (S i)] [Fintype U] in
theorem complement (i : Bool) : (a.recv i)ᶜ = onlyFor a (!i) := by
  ext j
  obtain ⟨b,hb⟩ := a.live j
  cases i <;> cases b <;> simp [onlyFor,shared] <;> tauto

theorem payBoth (i : Bool) :
    firstCharge s a i + extra s a i + extra s a (!i) ≤ listCost s a := by
  let q := jointLaw s a.kernel
  have he : cond q (a.readAt univ) (s.x ∘ Prod.fst) ≤
      cond q (a.readAt (a.recv i)) (s.x ∘ Prod.fst) + tailH s a s.x (!i) := by
    have h := split_view q (fun j => a.u j ∘ Prod.snd) (a.recv i)
      ((a.recv i)ᶜ) (s.x ∘ Prod.fst)
    rw [show a.recv i ∪ (a.recv i)ᶜ = univ by ext j; simp,complement] at h
    refine h.le.trans (add_le_add le_rfl ?_)
    change cond q (a.readAt (onlyFor a (!i))) (fun z => (a.readAt (a.recv i) z,s.x z.1)) ≤ _
    apply refine_cond
    intro c d
    simp only [Prod.mk.injEq,Layers.read_eq]
    exact fun h => ⟨fun j hj => h.1 j (by rw [← union_eq a i]; exact mem_union_left _ hj),h.2⟩
  have hp : tailH s a (s.y (!i)) (!i) ≤ ∑ j ∈ onlyFor a (!i), charge s a j :=
    a.pay s (!i) _ (shared a) sdiff_subset (by rw [union_eq])
  have hu := sum_add_sum_compl (a.recv i) (charge s a)
  rw [complement] at hu
  have hc : firstCharge s a i =
      cond q (a.readAt (shared a)) (s.y i ∘ Prod.fst) -
      cond q (a.readAt (shared a)) (s.x ∘ Prod.fst) :=
    markov_simple s.law s.x (s.y i) a.kernel (view a.u (shared a))
  rw [hc,extra_eq,extra_eq]
  change _ ≤ (∑ j, charge s a j) - cond q (a.readAt univ) (s.x ∘ Prod.fst)
  have hi := a.fullPay s i
  rw [part] at hi
  unfold q at *
  rw [part] at he
  linarith only [he,hi,hp,hu]

theorem collapse : commonCost s (bundle a) ≤ listCost s a := by
  change univ.sup' univ_nonempty (firstCharge s a) + ∑ i, extra s a i ≤ _
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (firstCharge s a)
  rw [hi,Fintype.sum_bool]
  have t := payBoth s a i
  cases i <;> simp only [Bool.not_false,Bool.not_true] at t <;> linarith

omit [Fintype J] [LinearOrder J] [Fintype U] in
theorem inclusion : region (listPoints s) ⊆ region (commonPoints s) := by
  apply region_mono
  rintro z ⟨K,J,U,ik,ij,lj,iu,a,rfl⟩
  exact ⟨_,⟨_,_,_,ik,inferInstance,inferInstance,bundle a,rfl⟩,collapse s a,le_rfl⟩

omit [Fintype J] [LinearOrder J] [Fintype U] in
theorem converse (d : Bool → ℝ) : C s d ≤ L s d :=
  boundary_anti (inclusion s) d

end Pair
end HB
