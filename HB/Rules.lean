module
public import HB.Regions

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB
variable {Ω K X Y U V Z J : Type} [Fintype Ω] (p : Law Ω)

theorem swap (u : Ω → U) (v : Ω → V) (z : Ω → Z) :
    cmi p u v z = cmi p v u z := by
  unfold cmi cond
  rw [H_congr p (f := fun i => (u i,v i,z i)) (g := fun i => (v i,u i,z i))
    (by intros; simp [and_left_comm])]
  ring

theorem refine_cond [Fintype U] [Fintype V] [Fintype Z] (u : Ω → U)
    (v : Ω → V) (z : Ω → Z) (h : ∀ i j, v i = v j → z i = z j) :
    cond p u v ≤ cond p u z := by
  have eq : cond p u v = cond p u (fun i => (v i,z i)) := by
    apply cond_congr _ (fun _ _ => Iff.rfl)
    simpa using h
  rw [eq]
  exact less_info p u (fun i => (v i,z i)) Prod.snd

theorem known (u : Ω → U) (v : Ω → V) (h : ∀ i j, v i = v j → u i = u j) :
    cond p u v = 0 := by
  apply sub_eq_zero.mpr
  apply H_congr
  intro i j
  simp only [Prod.mk.injEq]
  exact ⟨And.right,fun e => ⟨h i j e,e⟩⟩

theorem view_eq (u : J → K → U) (s : Finset J) (a b : K) :
    view u s a = view u s b ↔ ∀ j ∈ s, u j a = u j b :=
  ⟨fun h j hj => congrFun h ⟨j,hj⟩,fun h => funext fun j => h _ j.property⟩

theorem split_view [DecidableEq J] (u : J → Ω → U) (s t : Finset J) (v : Ω → V) :
    cond p (view u (s ∪ t)) v = cond p (view u s) v +
      cond p (view u t) (fun i => (view u s i,v i)) := by
  refine Eq.trans ?_ (cond_chain p (view u t) (view u s) v)
  apply cond_congr _ _ (fun _ _ => Iff.rfl)
  intro i j
  simp only [Prod.mk.injEq,view_eq,mem_union]
  grind

theorem chain [LinearOrder J] (u : J → Ω → U) (s : Finset J) (v : Ω → V) :
    cond p (view u s) v =
      ∑ j ∈ s, cond p (u j) (fun i => (view u (past s j) i,v i)) := by
  induction s using Finset.induction_on_max with
  | empty =>
    rw [sum_empty]
    apply known
    simp [view_eq]
  | insert a s hs ih =>
    have ha : a ∉ s := fun h => (hs _ h).false
    have hp : past (insert a s) a = s := by
      ext j
      simp only [past,mem_filter,mem_insert]
      grind
    have hq (j) (hj : j ∈ s) : past (insert a s) j = past s j := by
      ext b
      simp only [past,mem_filter,mem_insert]
      grind
    rw [sum_insert ha,hp,add_comm]
    refine Eq.trans ?_ ((cond_chain p (u a) (view u s) v).trans ?_)
    · apply cond_congr _ _ (fun _ _ => Iff.rfl)
      intros
      simp [view_eq]
    · rw [ih]
      congr 1
      exact sum_congr rfl fun j hj => by rw [hq j hj]

variable [Fintype K]

theorem extend_mean (k : Ω → Law K) (f : Ω × K → ℝ) :
    (p.extend k).mean f = p.mean fun i => (k i).mean fun z => f (i,z) := by
  simp only [Law.extend, Law.mean, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem kernel_entropy [Fintype V] (g : Ω → V) (k : V → Law K) (u : K → U) :
    cond (p.extend (k ∘ g)) (u ∘ Prod.snd) (g ∘ Prod.fst) =
    p.mean (fun i => H (k (g i)) u) := by
  have mass (v : V) (a : U) :
      (p.extend (k ∘ g)).mass (fun z => (u z.2,g z.1)) (a,v) =
      p.mass g v * (k v).mass u a := by
    simp only [Law.mass, Law.extend, Fintype.sum_prod_type, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : g j = v <;> simp [h]
  have base (v : V) :
      (p.extend (k ∘ g)).mass (g ∘ Prod.fst) v = p.mass g v := by
    simp only [Law.mass,Law.extend,Fintype.sum_prod_type,Function.comp_apply]
    apply sum_congr rfl
    intro i _
    by_cases h : g i = v <;> simp [h,← mul_sum,Law.total]
  unfold cond H
  rw [extend_mean,extend_mean]
  simp only [Function.comp_apply,base,mass]
  unfold Law.mean
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases (p.nonneg i).eq_or_lt with he|hi
  · simp [← he]
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rcases ((k (g i)).nonneg j).eq_or_lt with he|hj
  · simp [← he]
  dsimp only [lg]
  rw [Real.logb_mul (p.mass_pos g i hi).ne' ((k (g i)).mass_pos u j hj).ne']
  ring

theorem markov [Fintype X] [Fintype Y] (x : Ω → X) (y : Ω → Y)
    (k : X → Law K) (u : K → U) (v : K → V) :
    let q := p.extend (k ∘ x)
    cmi q (x ∘ Prod.fst) (u ∘ Prod.snd) (fun z => (v z.2,y z.1)) =
    cond q (u ∘ Prod.snd) (fun z => (v z.2,y z.1)) -
    cond q (u ∘ Prod.snd) (fun z => (v z.2,x z.1)) := by
  intro q
  have drop {D : Type} (f : K → D) :
      cond q (f ∘ Prod.snd) (fun z => (x z.1,y z.1)) =
      cond q (f ∘ Prod.snd) (x ∘ Prod.fst) :=
    (kernel_entropy p (fun i => (x i,y i)) (k ∘ Prod.fst) f).trans
      (kernel_entropy p x k f).symm
  have e := drop (fun i => (u i,v i))
  have ev := drop v
  simp only [Function.comp_def] at e ev
  rw [cond_chain q (fun z => u z.2) (fun z => v z.2),
    cond_chain q (fun z => u z.2) (fun z => v z.2), ev] at e
  rw [swap]
  unfold cmi
  congr 1
  refine Eq.trans ?_ (add_left_cancel e)
  apply cond_congr _ (fun _ _ => Iff.rfl)
  intros
  simp [and_left_comm]

end HB
