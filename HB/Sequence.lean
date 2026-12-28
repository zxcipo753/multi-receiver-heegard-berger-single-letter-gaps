module
public import HB.Peel

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Topology
namespace HB.Sequence
variable {Ω X I J K U : Type} {Y A : I → Type}
  [Fintype Ω] [Fintype X] [Fintype K] [Fintype U]
  [Fintype I] [Fintype J] [LinearOrder J] [∀ i, Fintype (Y i)]
  (s : Problem I Ω X Y A) (l : Layers I X Y A K J U)

omit [Fintype X] [Fintype U] [∀ i, Fintype (Y i)] in
theorem terminal (n : ℕ) : ∃ p : Plan (X := X) l univ n, p.bits = 0 ∧
    ∀ (w : Word (Ω × K) n) (D : I → ℝ),
      good s l p D (Prod.fst ∘ w) (view l.u univ ∘ Prod.snd ∘ w) ↔
      ∀ i, (∑ t, s.loss i (s.x (w t).1) (l.decode i (w t).2 (s.y i (w t).1))) ≤ n * D i := by
  let k₀ := (l.kernel (s.x s.law.some_pos.choose)).some_pos.choose
  let rep := fun i (a : seen l univ i → U) =>
    if h : ∃ k, view l.u (seen l univ i) k = a then h.choose else k₀
  have eq (i k) : l.decode i (rep i (view l.u (seen l univ i) k)) = l.decode i k := by
    apply l.localRule
    have ht : view l.u (seen l univ i) (rep i (view l.u (seen l univ i) k)) =
        view l.u (seen l univ i) k := by
      unfold rep; split
      · rename_i h; exact h.choose_spec
      · rename_i h; exact (h ⟨k,rfl⟩).elim
    apply (view_eq _ _ _ _).mpr
    exact fun j hj => (view_eq _ _ _ _).mp ht _ (mem_inter.mpr ⟨mem_univ _,hj⟩)
  let p : Plan (X := X) l univ n :=
    ⟨0,fun _ _ => ⟨0,by simp⟩,fun i _ y a t => l.decode i (rep i (a t)) (y t)⟩
  refine ⟨p,rfl,fun w D => ?_⟩
  change (∀ i, (∑ t, s.loss i (s.x (w t).1)
    (l.decode i (rep i (view l.u (seen l univ i) (w t).2)) (s.y i (w t).1))) ≤ n * D i) ↔ _
  simp only [eq]

omit [Fintype X] [Fintype U] [∀ i, Fintype (Y i)] in
theorem start (η : ℝ) (hη : 0 < η) :
    ready s l (fun i => errors s l.kernel l.decode i + η) univ 0 := by
  intro ε δ he hd
  let p := jointLaw s l.kernel
  let f := fun i (z : Ω × K) => s.loss i (s.x z.1) (l.decode i z.2 (s.y i z.1))
  let V := ∑ i, Typical.variance p (f i) / η^2
  have ht := (tendsto_const_nhds (x := V)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_lt_const hd,eventually_gt_atTop 0] with n hn hp
  obtain ⟨c,hc,eq⟩ := terminal s l n
  refine ⟨c,by simp [hc,he.le],?_⟩
  unfold failure
  simp_rw [eq]
  exact (Typical.union_bound p f hη hp).trans hn.le

theorem walk (D : I → ℝ) (S : Finset J) (init : ∀ j ∈ S, ∀ t < j, t ∈ S)
    (R : ℝ) (h : ready s l D S R) :
    ready s l D ∅ ((∑ j ∈ S, net s l j) + R) := by
  induction S using Finset.induction_on_max generalizing R with
  | empty => simpa using h
  | insert j S hj ih =>
    have ht : S = past univ j := by
      ext r
      simp only [past,mem_filter,mem_univ,true_and]
      exact ⟨hj r,fun hr => (mem_insert.mp (init j (mem_insert_self _ _) r hr)).resolve_left hr.ne⟩
    have hi : ∀ i ∈ S, ∀ t < i, t ∈ S := by
      intro i hi t hti
      rw [ht]
      exact mem_filter.mpr ⟨mem_univ _,hti.trans (hj i hi)⟩
    let _ : Nonempty U := ⟨l.u j (l.kernel (s.x s.law.some_pos.choose)).some_pos.choose⟩
    rw [sum_insert (show j ∉ S from fun h => (hj j h).false),add_comm (net s l j),add_assoc]
    exact ih hi _ (peel s l j ht _ _ h)

theorem empty_ready (η : ℝ) (hη : 0 < η) :
    ready s l (fun i => errors s l.kernel l.decode i + η) ∅ (listCost s l) := by
  have h := walk s l _ univ (fun _ _ _ _ => mem_univ _) 0 (start s l η hη)
  have eq : (∑ j, net s l j) = listCost s l := by
    unfold net listCost
    rw [sum_sub_distrib]
    exact congrArg (fun t => (∑ j, charge s l j) - t) (chain (jointLaw s l.kernel)
      (fun j => l.u j ∘ Prod.snd) univ (s.x ∘ Prod.fst)).symm
  rwa [add_zero,eq] at h

def zeroView (T : Finset J) (h : T = ∅) : T → U :=
  fun a => False.elim (by have := a.property; simp [h] at this)

def finish {n : ℕ} (p : Plan (X := X) l ∅ n) : Block I X Y A n :=
  ⟨p.bits,fun w => p.enc w (fun _ => zeroView _ rfl),
    fun i m y => p.dec i m y (fun _ => zeroView _ (by simp [seen]))⟩

omit [Fintype X] [Fintype J] [Fintype U] [∀ i, Fintype (Y i)] in
theorem finish_loss {n : ℕ} (p : Plan (X := X) l ∅ n) (hn : 0 < n) (D : I → ℝ)
    (hD : 0 ≤ D) (i : I) (M : ℝ) (bound : ∀ x v, s.loss i x v ≤ M) :
    (blockPoint s (finish l p)).2 i ≤ D i + M * failure s l p D := by
  let c := finish l p
  let f := fun w : Word Ω n => ∑ t, s.loss i (s.x (w t))
    (c.decode i (c.encode (s.x ∘ w)) (s.y i ∘ w) t)
  let q := jointLaw s l.kernel
  have eq : q.push Prod.fst = s.law := by
    have he : (q.push Prod.fst).p = s.law.p := by
      funext o
      change q.mass Prod.fst o = _
      rw [Law.mass_test]
      unfold q jointLaw
      rw [extend_mean]
      simp [Law.mean,Law.total]
    generalize q.push Prod.fst = a at *
    cases a; cases h : s.law
    rw [h] at he
    congr
  change (s.law.iid n).mean f / n ≤ _
  rw [← eq,← Law.iid_expect,← Law.mean_div,failure,← Law.mean_scale,← (q.iid n).mean_const (D i),
    ← Law.mean_add]
  apply Law.mean_mono
  intro w
  unfold Typical.miss
  split
  · rename_i h
    rw [mul_zero,add_zero,div_le_iff₀ (by positivity : (0:ℝ) < n),mul_comm]
    have h₁ : (view l.u ∅ ∘ Prod.snd ∘ w) = fun _ => zeroView _ rfl := by
      funext _ r; exact (Finset.notMem_empty _ r.property).elim
    specialize h i
    rw [h₁] at h
    have h₂ : (fun (_ : Fin n) (r : seen l ∅ i) =>
        (zeroView (U := U) ∅ rfl) ⟨r.1,(mem_inter.mp r.2).1⟩) =
        fun _ => zeroView (U := U) (seen l ∅ i) (by simp [seen]) := by
      funext _ r; have := r.property; simp [seen] at this
    simp only [h₂] at h
    exact h
  · rw [mul_one]
    refine (le_trans ?_ (le_add_of_nonneg_left (hD i)))
    rw [div_le_iff₀ (by positivity : (0:ℝ) < n)]
    unfold f
    refine (sum_le_sum (fun t _ => bound _ _)).trans_eq ?_
    simp [mul_comm]

end HB.Sequence
