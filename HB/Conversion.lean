module
public import HB.Pair
public import HB.Product

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB
namespace Common
variable {I Ω X K W P : Type} {Y A : I → Type} [Fintype I] [Nonempty I] [Fintype Ω]
  [Fintype K] [Fintype W] [Fintype P] [Nonempty P]
  (s : Problem I Ω X Y A) (a : Common I X Y A K W P)

def fresh (x : X) := (a.kernel x).recouple a.w a.priv

omit [Nonempty I] in
theorem test (i : I) (f : Ω → W → P → ℝ) :
    (jointLaw s a.fresh).mean (fun z => f z.1 z.2.1 (z.2.2 i)) =
    (jointLaw s a.kernel).mean (fun z => f z.1 (a.w z.2) (a.priv i z.2)) := by
  unfold jointLaw
  rw [extend_mean,extend_mean]
  exact s.law.mean_congr fun z _ =>
    (a.kernel (s.x z)).recouple_mean a.w a.priv i (f z)

def rule (i : I) (w : W) (p : P) : Y i → A i :=
  if h : ∃ z, a.w z = w ∧ a.priv i z = p then a.decode i h.choose
  else a.decode i (a.kernel (s.x s.law.some_pos.choose)).some_pos.choose

omit [Fintype W] [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] in
theorem rule_eq (i : I) (z : K) : a.rule s i (a.w z) (a.priv i z) = a.decode i z := by
  unfold rule
  split
  · next h => exact a.localRule _ _ _ h.choose_spec.1 h.choose_spec.2
  · next h => exact False.elim (h ⟨z,rfl,rfl⟩)

def symbol : Option I → W × (I → P) → W ⊕ P
  | none, z => Sum.inl z.1
  | some i, z => Sum.inr (z.2 i)

local instance optOrder : LinearOrder (Option I) :=
  let _ := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  WithBot.linearOrder

omit [Nonempty I] in
theorem lt_some (i : I) : @LT.lt (Option I) optOrder.toLT none (some i) := by
  let _ := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  exact WithBot.bot_lt_coe i

def layers : Layers I X Y A (W × (I → P)) (Option I) (W ⊕ P) where
  kernel := a.fresh
  u := symbol
  recv i := {none, some i}
  live j := by
    cases j with
    | none => exact ⟨Classical.arbitrary I,by simp⟩
    | some i => exact ⟨i,by simp⟩
  decode i z := a.rule s i z.1 (z.2 i)
  localRule := by
    intro i c d h
    rw [view_eq] at h
    have h₁ : c.1 = d.1 := Sum.inl.inj (h none (by simp))
    have h₂ : c.2 i = d.2 i := Sum.inr.inj (h (some i) (by simp))
    rw [h₁,h₂]

theorem same_loss :
    errors s (a.layers s).kernel (a.layers s).decode = errors s a.kernel a.decode := by
  funext i
  have h := test s a i (fun o w p => s.loss i (s.x o) (a.rule s i w p (s.y i o)))
  simp only [rule_eq] at h
  exact h

def baseH {D : Type} (v : Ω → D) := cond (jointLaw s a.kernel)
  (a.w ∘ Prod.snd) (v ∘ Prod.fst)

def privateH {D : Type} (i : I) (v : Ω → D) := cond (jointLaw s a.kernel)
  (a.priv i ∘ Prod.snd) (fun z => (a.w z.2,v z.1))

theorem first (i : I) : term s (a.layers s) none i = a.baseH s (s.y i) := by
  have h : past ((a.layers s).recv i) none = ∅ := by
    ext j
    simp only [past,layers,mem_filter,mem_insert,mem_singleton,notMem_empty,iff_false]
    rintro ⟨rfl|rfl,h⟩
    · exact @lt_irrefl _ optOrder.toPreorder _ h
    · exact @lt_asymm _ optOrder.toPreorder _ _ (lt_some i) h
  unfold term
  rw [h]
  refine Eq.trans ?_ (Law.same_cond (jointLaw s a.fresh) (jointLaw s a.kernel)
    (fun z => z.2.1) (a.w ∘ Prod.snd) (s.y i ∘ Prod.fst) (s.y i ∘ Prod.fst)
    (fun f => test s a i (fun o w _ => f w (s.y i o))))
  apply cond_congr
  · intros; simp [layers,symbol]
  · intros; simp [view_eq]

theorem later (i : I) : term s (a.layers s) (some i) i = a.privateH s i (s.y i) := by
  have h : past ((a.layers s).recv i) (some i) = {none} := by
    ext j
    simp only [past,layers,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨e|e,h⟩
      · exact e
      · subst j; exact False.elim (@lt_irrefl _ optOrder.toPreorder _ h)
    · rintro rfl; exact ⟨Or.inl rfl,lt_some i⟩
  unfold term
  rw [h]
  refine Eq.trans ?_ (Law.same_cond (jointLaw s a.fresh) (jointLaw s a.kernel)
    (fun z => z.2.2 i) (a.priv i ∘ Prod.snd) (fun z => (z.2.1,s.y i z.1))
    (fun z => (a.w z.2,s.y i z.1)) (fun f => test s a i (fun o w p => f p (w,s.y i o))))
  apply cond_congr
  · intros; simp [layers,symbol]
  · intros; simp [view_eq,layers,symbol]

theorem totalH [Fintype X] :
    cond (jointLaw s (a.layers s).kernel) (view (a.layers s).u univ ∘ Prod.snd)
      (s.x ∘ Prod.fst) = a.baseH s s.x + ∑ i, a.privateH s i s.x := by
  have e (i : I) : a.privateH s i s.x =
      s.law.mean (fun z => cond (a.kernel (s.x z)) (a.priv i) a.w) := by
    have t := kernel_entropy s.law s.x a.kernel (fun z => (a.priv i z,a.w z))
    simp only [Function.comp_def] at t
    rw [cond_chain (s.law.extend (fun o => a.kernel (s.x o))) (fun z => a.priv i z.2) (fun z => a.w z.2)] at t
    have b := kernel_entropy s.law s.x a.kernel a.w
    simp only [Function.comp_def] at b
    rw [b] at t
    have v := eq_sub_of_add_eq' t
    refine v.trans ?_
    simp only [cond,Law.mean,mul_sub,sum_sub_distrib]
  have hh : cond (jointLaw s (a.layers s).kernel) (view (a.layers s).u univ ∘ Prod.snd)
      (s.x ∘ Prod.fst) = s.law.mean (fun z => H (a.fresh (s.x z)) id) := by
    refine Eq.trans ?_ (kernel_entropy s.law s.x a.fresh id)
    apply cond_congr _ _ (fun _ _ => Iff.rfl)
    intro c d
    simp only [Function.comp_apply,view_eq,mem_univ,true_implies,id_eq]
    constructor
    · intro ht
      exact Prod.ext (Sum.inl.inj (ht none)) (funext fun i => Sum.inr.inj (ht (some i)))
    · intro ht j; rw [ht]
  rw [hh]
  have b : a.baseH s s.x = s.law.mean (fun z => H (a.kernel (s.x z)) a.w) :=
    kernel_entropy s.law s.x a.kernel a.w
  simp only [b,e,fresh,Law.recouple_entropy,← Law.mean_sum]
  simp only [Law.mean,mul_add,sum_add_distrib]

theorem convert_cost [Fintype X] [∀ i, Fintype (Y i)] :
    listCost s (a.layers s) = commonCost s a := by
  have f : charge s (a.layers s) none =
      univ.sup' univ_nonempty (fun i => a.baseH s (s.y i)) := by
    unfold charge
    apply le_antisymm
    · exact sup'_le _ _ fun i _ => (first s a i).le.trans
        (le_sup' (fun i => a.baseH s (s.y i)) (mem_univ i))
    · apply sup'_le
      intro i _
      rw [← first]
      exact le_sup' _ (mem_filter.mpr ⟨mem_univ _,by simp [layers]⟩)
  have g (i : I) : charge s (a.layers s) (some i) = a.privateH s i (s.y i) := by
    rw [← later]
    apply le_antisymm
    · apply Layers.charge_le
      intro j hj
      have h : i = j := by simpa [layers] using hj
      rw [h]
    · exact Layers.le_charge _ _ _ _ (by simp [layers])
  have w (i : I) : cmi (jointLaw s a.kernel) (s.x ∘ Prod.fst) (a.w ∘ Prod.snd)
      (s.y i ∘ Prod.fst) = a.baseH s (s.y i) - a.baseH s s.x :=
    markov_simple s.law s.x (s.y i) a.kernel a.w
  have p (i : I) : cmi (jointLaw s a.kernel) (s.x ∘ Prod.fst) (a.priv i ∘ Prod.snd)
      (fun z => (a.w z.2,s.y i z.1)) =
        a.privateH s i (s.y i) - a.privateH s i s.x :=
    markov s.law s.x (s.y i) a.kernel (a.priv i) a.w
  unfold listCost commonCost
  rw [Fintype.sum_option,f,totalH]
  dsimp only
  simp only [g,w,Function.comp_apply,p,sum_sub_distrib]
  have he (u : I → ℝ) (b : ℝ) :
      univ.sup' univ_nonempty (fun i => u i - b) = univ.sup' univ_nonempty u - b := by
    obtain ⟨j,hj,h⟩ := exists_mem_eq_sup' univ_nonempty u
    exact le_antisymm (sup'_le _ _ fun i hi => sub_le_sub (le_sup' u hi) le_rfl)
      (by rw [h]; exact le_sup' (fun i => u i - b) hj)
  rw [he]
  ring

end Common
variable {I Ω X : Type} {Y A : I → Type} [Fintype Ω] [Fintype X] [∀ i, Fintype (Y i)]
  [Fintype I] [Nonempty I] (s : Problem I Ω X Y A)

theorem common_inclusion : commonPoints s ⊆ listPoints s := by
  rintro _ ⟨K,W,P,ik,iw,ip,a,rfl⟩
  let _ : Nonempty P := ⟨a.priv (Classical.arbitrary I)
    (a.kernel (s.x s.law.some_pos.choose)).some_pos.choose⟩
  refine ⟨W × (I → P),Option I,W ⊕ P,inferInstance,inferInstance,Common.optOrder,inferInstance,a.layers s,?_⟩
  rw [Common.convert_cost,Common.same_loss]

theorem list_le_common (d : I → ℝ) : L s d ≤ C s d :=
  boundary_anti (region_mono fun z hz => ⟨z,common_inclusion s hz,le_rfl⟩) d

theorem pair_identity {S B : Bool → Type} [∀ i, Fintype (S i)]
    (t : Problem Bool Ω X S B) (d : Bool → ℝ) : L t d = C t d :=
  le_antisymm (list_le_common t d) (Pair.converse t d)

end HB
