module
public import HB.Potential
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Grid

theorem trim {R : Type} (r : R → R) (inv : Function.Involutive r) (n : ℕ)
    (s : Finset R) (closed : ∀ x ∈ s, r x ∈ s) (large : 2*n ≤ #s) :
    ∃ t ⊆ s, #t = 2*n ∧ ∀ x ∈ t, r x ∈ t := by
  induction n generalizing s with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    by_cases h : ∃ x ∈ s, x ≠ r x
    · obtain ⟨x,hx,ne⟩ := h
      let p := ({x,r x} : Finset R)
      have hp : p ⊆ s := insert_subset hx (singleton_subset_iff.mpr (closed x hx))
      have pc : #p = 2 := card_pair ne
      have cp : ∀ y ∈ p, r y ∈ p := by simp [p,inv x]
      have rest : ∀ y ∈ s \ p, r y ∈ s \ p := by
        intro y hy
        obtain ⟨a,b⟩ := mem_sdiff.mp hy
        exact mem_sdiff.mpr ⟨closed _ a,fun z => b (by simpa only [inv y] using cp _ z)⟩
      have b := card_sdiff_add_card_eq_card hp
      obtain ⟨t,ht,ct,st⟩ := ih _ rest (by omega)
      refine ⟨t ∪ p,union_subset (ht.trans sdiff_subset) hp,?_,?_⟩
      · rw [card_union_of_disjoint (disjoint_left.mpr (fun y hy => (mem_sdiff.mp (ht hy)).2))]
        omega
      · intro y hy
        exact mem_union.mpr ((mem_union.mp hy).imp (st y) (cp y))
    · push Not at h
      obtain ⟨t,ht,ct⟩ := exists_subset_card_eq large
      exact ⟨t,ht,ct,fun x hx => by rwa [← h x (ht hx)]⟩

abbrev Rec (N : Type) := (N × N) × (N × N)
variable {N : Type} [Fintype N]

def turn (t : Bool) (x : Rec N) := if t then x.swap else x

omit [Fintype N] in
theorem twice (t : Bool) (x : Rec N) : turn t (turn t x) = x := by cases t <;> rfl

def label (u : Bool) (x : Rec N) : Finset (Rec N) := {x,turn u x}
def table (z : Test N) (i : N × N) : Rec N := turn z.2.1 (i,(z.2.2.1 i.1,z.2.2.2 i.2))
def key (u : Bool) (z : Test N) (i : N × N) := label u (table z i)
def param (u : Bool) := if u then binary else tagged

omit [Fintype N] in
theorem inject (z : Test N) : Function.Injective (table z) := by
  intro i j h
  apply_fun turn z.2.1 at h
  unfold table at h
  rw [twice,twice] at h
  exact (Prod.mk.inj h).1

theorem count (u : Bool) (z : Test N) (k : Finset (Rec N)) :
    #{i | key u z i = k} ≤ (param u).D := by
  let s := univ.filter fun i => key u z i = k
  by_cases he : s.Nonempty
  · obtain ⟨i,hi⟩ := he
    have h (j) (hj : j ∈ s) : table z j ∈ label u (table z i) := by
      change table z j ∈ key u z i
      rw [(mem_filter.mp hi).2,← (mem_filter.mp hj).2]
      exact mem_insert_self _ _
    have le := card_le_card (show s.image (table z) ⊆ label u (table z i) from
      image_subset_iff.mpr h)
    rw [card_image_of_injective _ (inject z)] at le
    refine le.trans ?_
    cases u
    · simp [param,tagged,label,turn]
    · exact (card_insert_le _ _).trans (by simp [param,binary])
  · change #s ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _

theorem largest (size : Fintype.card N = 256) (d : Rec N → Color) :
    ∃ c, 2*2^29 ≤ #{x | d x = c} := by
  by_contra! h
  have e := sum_card_fiberwise_eq_card_filter univ univ d
  have b := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset Color).Nonempty) (fun c _ => h c)
  rw [e] at b
  norm_num [Rec,Color,size] at b

end HB.Grid
