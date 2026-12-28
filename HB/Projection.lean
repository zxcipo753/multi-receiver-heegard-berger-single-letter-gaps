module
public import HB.Marginal

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB.Groups
open Allocation

variable {G I Ω X R K J U : Type} {Y A : I → Type} [Fintype Ω] [∀ i, Fintype (Y i)]
  [Fintype I] [Fintype K] [Fintype J] [LinearOrder J] [LinearOrder G]
  {s : Problem I Ω X Y A} {B : G → Type} [∀ g, Fintype (B g)] [∀ g, Nonempty (B g)]
  [Fintype G] (family : ∀ g, Group s (B g) R) (l : Layers I X Y A K J U)

structure Assignment where
  owner : J → G
  reaches : ∀ j, ∃ b, j ∈ l.recv ((family (owner j)).index b)
  earliest : ∀ j g b, j ∈ l.recv ((family g).index b) → owner j ≤ g

omit [Fintype J] [LinearOrder J] [∀ g, Fintype (B g)] [∀ g, Nonempty (B g)] in
theorem assign (cover : ∀ i, ∃ g b, (family g).index b = i) :
    Nonempty (Assignment family l) := by
  let T := fun j => univ.filter (fun g => ∃ b, j ∈ l.recv ((family g).index b))
  have hn (j) : (T j).Nonempty := by
    obtain ⟨i,h⟩ := l.live j
    obtain ⟨g,b,rfl⟩ := cover i
    exact ⟨g,mem_filter.mpr ⟨mem_univ _,b,h⟩⟩
  exact ⟨⟨fun j => (T j).min' (hn j),
    fun j => (mem_filter.mp (min'_mem _ (hn j))).2,
    fun j g b h => min'_le _ _ (mem_filter.mpr ⟨mem_univ _,b,h⟩)⟩⟩

variable {family l} (a : Assignment family l) (g : G)

def Assignment.seen (b : B g) := univ.filter fun j =>
  a.owner j ≠ g ∨ j ∈ l.recv ((family g).index b)

def Assignment.value (j : J) (z : K) :=
  if a.owner j ≤ g then some (l.u j z) else none

variable [Nonempty K]
def Assignment.projected : Layers (B g) R (fun b => Y ((family g).index b))
    (fun b => A ((family g).index b)) K J (Option U) where
  kernel := (family g).marginal l.kernel
  recv := a.seen g
  u := a.value g
  decode b := l.decode ((family g).index b)
  live j := by
    by_cases h : a.owner j = g
    · subst g
      obtain ⟨b,hb⟩ := a.reaches j
      exact ⟨b,mem_filter.mpr ⟨mem_univ _,Or.inr hb⟩⟩
    · exact ⟨Classical.arbitrary _,mem_filter.mpr ⟨mem_univ _,Or.inl h⟩⟩
  localRule := by
    intro b c d h
    apply l.localRule
    rw [view_eq] at h ⊢
    intro j hj
    have e : j ∈ a.seen g b := mem_filter.mpr ⟨mem_univ _,Or.inr hj⟩
    simpa only [Assignment.value,a.earliest j g b hj,↓reduceIte,Option.some.injEq] using h j e

variable [Fintype R]

omit [Fintype G] in
theorem Assignment.loss (b : B g) :
    errors (family g).problem (a.projected g).kernel (a.projected g).decode b =
    errors s l.kernel l.decode ((family g).index b) := by
  let h := family g
  refine (h.project l.kernel b (fun r z y => h.cost b r (l.decode (h.index b) z y))).trans ?_
  exact Law.mean_congr _ fun z _ => (h.localLoss b _ _).symm

omit [Fintype G] in
theorem Assignment.subtraction :
    cond (jointLaw (family g).problem (a.projected g).kernel)
        (view (a.projected g).u univ ∘ Prod.snd) ((family g).problem.x ∘ Prod.fst) =
      cond (jointLaw s l.kernel) (l.readAt (through a.owner g))
        ((family g).problem.x ∘ Prod.fst) := by
  let h := family g
  let b := Classical.arbitrary (B g)
  refine Eq.trans (Law.same_cond _ (jointLaw s l.kernel) _ (view (a.value g) univ ∘ Prod.snd)
    _ (h.problem.x ∘ Prod.fst) (fun f =>
      h.project l.kernel b (fun r z _ => f (view (a.value g) univ z) r))) ?_
  apply cond_congr _ _ (fun _ _ => Iff.rfl)
  intro i k
  simp only [Function.comp_apply,view_eq,Layers.read_eq,through,mem_filter,mem_univ,true_and,
    true_implies,Assignment.value]
  constructor
  · intro e j hj
    simpa only [hj,↓reduceIte,Option.some.injEq] using e j
  · intro e j
    by_cases hj : a.owner j ≤ g <;> simp [hj,e]

omit [Fintype G] in
theorem Assignment.positive (j : J) (b : B g) :
    term (family g).problem (a.projected g) j b =
    cond (jointLaw s l.kernel) (a.value g j ∘ Prod.snd)
      (fun z => (view (a.value g) (past (a.seen g b) j) z.2,s.y ((family g).index b) z.1)) :=
  Law.same_cond _ _ _ _ _ _ fun f =>
    (family g).project l.kernel b (fun _ z y =>
      f (a.value g j z) (view (a.value g) (past (a.seen g b) j) z,y))

variable [Fintype U]

def previousPrice (j : J) :=
  cond (jointLaw s l.kernel) (l.u j ∘ Prod.snd)
    (l.readAt (past (prior a.owner g) j))

omit [Fintype G] in
theorem Assignment.price (j : J) :
    charge (family g).problem (a.projected g) j ≤
      (if a.owner j < g then previousPrice a g j else 0) +
      (if a.owner j = g then charge s l j else 0) := by
  apply Layers.charge_le
  intro b hb
  rw [a.positive]
  rcases lt_trichotomy (a.owner j) g with h|h|h
  · rw [ite_eq_left h,ite_eq_right h.ne,add_zero]
    unfold previousPrice
    refine le_trans (le_of_eq (cond_congr _ (g := l.u j ∘ Prod.snd)
      (fun i k => by simp [Assignment.value,h.le]) (fun _ _ => Iff.rfl))) ?_
    apply refine_cond
    intro i k e
    have he := (Prod.mk.inj e).1
    rw [view_eq] at he
    rw [Layers.read_eq]
    intro m hm
    obtain ⟨hm,hj⟩ := mem_filter.mp hm
    have hm' := (mem_filter.mp hm).2
    have hr : m ∈ past (a.seen g b) j :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inl hm'.ne⟩,hj⟩
    simpa only [Assignment.value,hm'.le,↓reduceIte,Option.some.injEq] using he m hr
  · rw [ite_eq_right (not_lt_of_ge h.ge),ite_eq_left h,zero_add]
    have ht : j ∈ l.recv ((family g).index b) :=
      ((mem_filter.mp (show j ∈ a.seen g b from hb)).2).resolve_left (not_not.mpr h)
    refine le_trans ?_ (l.le_charge s _ _ ht)
    refine le_trans (le_of_eq (cond_congr _ (g := l.u j ∘ Prod.snd)
      (fun i k => by simp [Assignment.value,h]) (fun _ _ => Iff.rfl))) ?_
    apply refine_cond
    intro i k e
    obtain ⟨he,hy⟩ := Prod.mk.inj e
    rw [view_eq] at he
    refine Prod.ext ?_ hy
    apply (view_eq _ _ _ _).mpr
    intro m hm
    obtain ⟨hm,hj⟩ := mem_filter.mp hm
    have hr : m ∈ past (a.seen g b) j :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inr hm⟩,hj⟩
    simpa only [Assignment.value,a.earliest m g b hm,↓reduceIte,Option.some.injEq] using he m hr
  · rw [ite_eq_right (not_lt_of_ge h.le),ite_eq_right h.ne',zero_add]
    exact (known _ _ _ (by intros; simp [Assignment.value,h.not_ge])).le


omit [Fintype G] in
theorem Assignment.localRate :
    listCost (family g).problem (a.projected g) ≤
     (∑ j ∈ univ.filter (fun j => a.owner j = g), charge s l j) -
     (cond (jointLaw s l.kernel) (l.readAt (through a.owner g))
       ((family g).problem.x ∘ Prod.fst) - H (jointLaw s l.kernel) (l.readAt (prior a.owner g))) := by
  have e : H (jointLaw s l.kernel) (l.readAt (prior a.owner g)) =
      ∑ j ∈ prior a.owner g, previousPrice a g j := by
    rw [← base]
    refine (chain _ (fun j => l.u j ∘ Prod.snd) (prior a.owner g) _).trans ?_
    apply sum_congr rfl
    intro j _
    exact cond_congr _ (fun _ _ => Iff.rfl) (by intros; simp [Layers.readAt,view_eq])
  unfold listCost
  rw [a.subtraction,e,prior,sum_filter,sum_filter]
  have h := sum_le_sum (s := univ) fun j _ => a.price g j
  rw [sum_add_distrib] at h
  linarith

theorem Assignment.totalRate
    (recover : ∀ o t, s.x o = s.x t ↔ ∀ g, (family g).problem.x o = (family g).problem.x t)
    (indep : H s.law s.x = ∑ g, H s.law (family g).problem.x) :
    (∑ g, listCost (family g).problem (a.projected g)) ≤ listCost s l := by
  let p := jointLaw s l.kernel
  have lift (D : Type) (f : Ω → D) : H p (f ∘ Prod.fst) = H s.law f := by
    apply Law.same_H
    intro k
    unfold p jointLaw
    rw [extend_mean]
    exact s.law.mean_congr fun i _ => Law.mean_const (l.kernel (s.x i)) (k (f i))
  have he : H p (s.x ∘ Prod.fst) = ∑ g, H p ((family g).problem.x ∘ Prod.fst) := by
    simp only [lift,indep]
  have hc := credits p (fun j => l.u j ∘ Prod.snd) a.owner (s.x ∘ Prod.fst)
    (fun g => (family g).problem.x ∘ Prod.fst) (fun i j => recover i.1 j.1) he
  apply le_trans (sum_le_sum fun i _ => a.localRate i)
  rw [sum_sub_distrib,sum_fiberwise]
  exact sub_le_sub le_rfl hc

theorem direct_projection (parts : ∀ g, Group s (B g) R)
    (cover : ∀ i, ∃ g b, (parts g).index b = i)
    (recover : ∀ o t, s.x o = s.x t ↔ ∀ g, (parts g).problem.x o = (parts g).problem.x t)
    (indep : H s.law s.x = ∑ g, H s.law (parts g).problem.x)
    (z : Point I) (hz : z ∈ listPoints s) :
    ∃ r : G → ℝ, (∑ g, r g) ≤ z.1 ∧
      ∀ g, (r g,fun b => z.2 ((parts g).index b)) ∈ listPoints (parts g).problem := by
  obtain ⟨K,J,U,ik,ij,lj,iu,l,rfl⟩ := hz
  let _ : Nonempty K := ⟨(l.kernel (s.x s.law.some_pos.choose)).some_pos.choose⟩
  obtain ⟨a⟩ := assign parts l cover
  refine ⟨_,a.totalRate recover indep,?_⟩
  intro g
  refine ⟨K,J,Option U,ik,ij,lj,inferInstance,a.projected g,?_⟩
  exact Prod.ext rfl (funext (a.loss g))

end HB.Groups
