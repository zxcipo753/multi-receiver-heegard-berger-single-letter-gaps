module
public import HB.Independent

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB.Groups

variable {I G X Ω R : Type} {Y A : I → Type} [Fintype Ω] [∀ i, Fintype (Y i)]
  [Fintype I] [Fintype G] [LinearOrder G] {s : Problem I Ω X Y A}
  {B : G → Type} [∀ g, Fintype (B g)] (parts : ∀ g, Group s (B g) R)

def flatten (p : Sigma B) := (parts p.1).index p.2

def combine (z : ∀ g, Point (B g)) (e : Sigma B ≃ I) : Point I :=
  (∑ g, (z g).1, fun i => (z (e.symm i).1).2 (e.symm i).2)

namespace Assembly
variable {K J U : G → Type} [∀ g, Fintype (K g)] [∀ g, Fintype (J g)]
  [∀ g, LinearOrder (J g)] [∀ g, Fintype (U g)]
  (l : ∀ g, Layers (B g) R (fun b => Y ((parts g).index b))
    (fun b => A ((parts g).index b)) (K g) (J g) (U g))

def joined (x : X) := Law.product (fun g => (l g).kernel ((parts g).part x))

def tag (g : G) (j : J g) : Lex (Sigma J) := toLex ⟨g,j⟩

def emit (j : Lex (Sigma J)) (z : (g : G) → K g) : Sigma U :=
  ⟨j.1,(l j.1).u j.2 (z j.1)⟩

variable (e : Sigma B ≃ I)
def received (i : I) : Finset (Lex (Sigma J)) :=
  ((l (e.symm i).1).recv (e.symm i).2).image (tag (e.symm i).1)

omit [Fintype I] [Fintype G] [∀ g, Fintype (J g)] [∀ g, Fintype (U g)] in
theorem received_at (g : G) (b : B g) :
    received parts l e (e ⟨g,b⟩) = ((l g).recv b).image (tag g) := by
  unfold received
  rw [e.symm_apply_apply]

omit [Fintype I] [∀ g, Fintype (J g)] [∀ g, LinearOrder (J g)] [∀ g, Fintype (U g)] in
theorem expectation (g : G) (f : Ω → K g → ℝ) :
    (jointLaw s (joined parts l)).mean (fun z => f z.1 (z.2 g)) =
    (jointLaw (parts g).problem (l g).kernel).mean (fun z => f z.1 z.2) := by
  unfold jointLaw
  rw [extend_mean,extend_mean]
  exact s.law.mean_congr fun o _ => Law.product_mean
    (fun i => (l i).kernel ((parts i).part (s.x o))) g (f o)

variable (he : ∀ g b, e ⟨g,b⟩ = (parts g).index b)

def align (p : Sigma B) (z : ∀ g, K g) (i : I) (h : (parts p.1).index p.2 = i) :
    Y i → A i := h ▸ (l p.1).decode p.2 (z p.1)

include he in
def read (i : I) (z : ∀ g, K g) : Y i → A i := by
  let p := e.symm i
  have h : (parts p.1).index p.2 = i := (he _ _).symm.trans (e.apply_symm_apply i)
  exact align parts l p z i h

omit [Fintype I] [Fintype G] [LinearOrder G] [∀ g, Fintype (J g)] [∀ g, LinearOrder (J g)] [∀ g, Fintype (U g)] in
theorem read_at (g : G) (b : B g) (z : ∀ g, K g) :
    read parts l e he ((parts g).index b) z = (l g).decode b (z g) := by
  have h : e.symm ((parts g).index b) = ⟨g,b⟩ := by rw [← he,e.symm_apply_apply]
  have t (p : Sigma B) (hp : p = ⟨g,b⟩) (h' : (parts p.1).index p.2 = (parts g).index b) :
      align parts l p z _ h' = (l g).decode b (z g) := by subst p; rfl
  exact t _ h ((he _ _).symm.trans (e.apply_symm_apply _))

omit [Fintype I] [Fintype G] [∀ g, Fintype (J g)] [∀ g, Fintype (U g)] in
include he in
theorem at_index (g : G) (b : B g) :
    received parts l e ((parts g).index b) = ((l g).recv b).image (tag g) := by
  rw [← he,received_at]

include he in
def pack : Layers I X Y A (∀ g, K g) (Lex (Sigma J)) (Sigma U) where
  kernel := joined parts l
  u := emit parts l
  recv := received parts l e
  live := by
    rintro ⟨g,j⟩
    obtain ⟨b,hb⟩ := (l g).live j
    exact ⟨e ⟨g,b⟩,by rw [received_at]; exact mem_image_of_mem (tag g) hb⟩
  decode := read parts l e he
  localRule := by
    intro i z w h
    obtain ⟨⟨g,b⟩,rfl⟩ := e.surjective i
    rw [he,at_index parts l e he,view_eq] at h
    rw [he,read_at,read_at]
    apply (l g).localRule
    rw [view_eq]
    intro j hj
    have t := h _ (mem_image_of_mem (tag g) hj)
    exact eq_of_heq (Sigma.mk.inj t).2

omit [∀ g, Fintype (J g)] [∀ g, Fintype (U g)] in
theorem losses (g : G) (b : B g) :
    errors s (pack parts l e he).kernel (pack parts l e he).decode ((parts g).index b) =
    errors (parts g).problem (l g).kernel (l g).decode b := by
  unfold errors
  simp only [pack,read_at,(parts g).localLoss]
  exact expectation parts l g (fun o k => (parts g).cost b ((parts g).part (s.x o))
    ((l g).decode b k (s.y ((parts g).index b) o)))


omit [∀ g, Fintype (J g)] in
theorem positive (g : G) (j : J g) :
    charge s (pack parts l e he) (tag g j) ≤ charge (parts g).problem (l g) j := by
  apply Layers.charge_le
  intro i hi
  obtain ⟨⟨k,b⟩,rfl⟩ := e.surjective i
  change tag g j ∈ received parts l e _ at hi
  rw [received_at] at hi
  obtain ⟨m,hm,ht⟩ := mem_image.mp hi
  have hg : k = g := congrArg (fun t : Lex (Sigma J) => t.1) ht
  subst k
  have hj : m = j := eq_of_heq (Sigma.mk.inj (toLex.injective ht)).2
  subst m
  rw [he]
  refine le_trans ?_ ((l g).le_charge _ _ _ hm)
  let q := jointLaw s (joined parts l)
  let v := fun z : Ω × (∀ g, K g) => (l g).u j (z.2 g)
  let w := fun z : Ω × (∀ g, K g) =>
    (view (l g).u (past ((l g).recv b) j) (z.2 g),s.y ((parts g).index b) z.1)
  have eq : cond q v w = term (parts g).problem (l g) j b :=
    Law.same_cond _ _ _ _ _ _ (fun f => expectation parts l g (fun o z =>
      f ((l g).u j z) (view (l g).u (past ((l g).recv b) j) z,s.y ((parts g).index b) o)))
  rw [← eq]
  unfold term
  refine le_trans (le_of_eq (cond_congr q (g := v) ?_ (fun _ _ => Iff.rfl))) ?_
  · intro c d
    change Sigma.mk (β := U) g (v c) = Sigma.mk (β := U) g (v d) ↔ _
    simp
  · apply refine_cond
    intro c d h
    obtain ⟨ht,hy⟩ := Prod.mk.inj h
    refine Prod.ext ?_ hy
    apply (view_eq _ _ _ _).mpr
    intro m hmem
    obtain ⟨hr,hlt⟩ := mem_filter.mp hmem
    rw [view_eq] at ht
    have hm' : tag g m ∈ past ((pack parts l e he).recv ((parts g).index b)) (tag g j) := by
      apply mem_filter.mpr
      exact ⟨by change _ ∈ received parts l e _; rw [at_index parts l e he]; exact mem_image_of_mem _ hr,
        Sigma.Lex.right _ _ hlt⟩
    exact eq_of_heq (Sigma.mk.inj (ht _ hm')).2

omit [∀ g, Fintype (U g)] in
theorem negative [Fintype R] [Fintype X] :
    cond (jointLaw s (pack parts l e he).kernel) (view (pack parts l e he).u univ ∘ Prod.snd)
      (s.x ∘ Prod.fst) =
    ∑ g, cond (jointLaw (parts g).problem (l g).kernel) (view (l g).u univ ∘ Prod.snd)
      ((parts g).problem.x ∘ Prod.fst) := by
  let v := fun g => view (l g).u univ
  have localH (g : G) := kernel_entropy s.law (parts g).problem.x (l g).kernel (v g)
  refine Eq.trans (kernel_entropy s.law s.x (joined parts l) (view (emit parts l) univ)) ?_
  refine Eq.trans ?_ (sum_congr rfl fun g _ => (localH g).symm)
  rw [← Law.mean_sum]
  apply Law.mean_congr
  intro o _
  refine Eq.trans ?_ (Law.product_H (fun g => (l g).kernel ((parts g).part (s.x o))) v)
  apply H_congr
  intro c d
  rw [view_eq,funext_iff]
  constructor
  · intro h g
    apply (view_eq _ _ _ _).mpr
    intro j _
    exact eq_of_heq (Sigma.mk.inj (h (tag g j) (mem_univ _))).2
  · rintro h ⟨g,j⟩ _
    exact congrArg (Sigma.mk g) ((view_eq _ _ _ _).mp (h g) j (mem_univ _))

theorem cost [Fintype R] [Fintype X] :
    listCost s (pack parts l e he) ≤ ∑ g, listCost (parts g).problem (l g) := by
  unfold listCost
  rw [negative,sum_sub_distrib]
  apply sub_le_sub _ le_rfl
  let f := charge s (pack parts l e he)
  have h : ∑ j, f j = ∑ p : Sigma J, f (toLex p) :=
    Fintype.sum_equiv ofLex _ _ (fun _ => rfl)
  rw [h,Fintype.sum_sigma]
  exact sum_le_sum fun g _ => sum_le_sum fun j _ => positive parts l e he g j

end Assembly
end HB.Groups
