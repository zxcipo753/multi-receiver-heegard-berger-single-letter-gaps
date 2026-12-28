module
public import HB.Threshold
public import HB.ChannelWord

@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Classical Topology
namespace HB.Hash
open Typical
variable {Ω X V I U : Type} {Y : I → Type} [Fintype Ω] [Fintype X] [Fintype V] [Fintype U] [Nonempty U]
  [Fintype I] (p : Law Ω) (v : Ω → V) (x : V → X) (u : Ω → U) (y : ∀ i, V → Y i)

def rule {D : Type} (d : Ω → D) {n : ℕ} (w : Word D n) :=
  Law.vector (p.given u d ∘ w)

theorem one_step (markov : ∀ f : V → U → ℝ, p.mean (fun o => f (v o) (u o)) =
      p.mean (fun o => (p.given u (x ∘ v) (x (v o))).mean (f (v o))))
    (H : ℝ) (hh : cond p u (x ∘ v) ≤ H) (hy : ∀ i, cond p u (y i ∘ v) ≤ H)
    (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Word V n → Word U n → Prop,
    ∃ (b : ℕ) (select : Word X n → Word U n) (send : Word U n → Fin (2^b))
      (read : ∀ i, Word (Y i) n → Fin (2^b) → Word U n),
      (b:ℝ) / n ≤ H - cond p u (x ∘ v) + ε ∧
      (p.iid n).mean (fun w =>
        let z := select (x ∘ v ∘ w)
        miss (G (v ∘ w) z ∧ ∀ i, read i (y i ∘ v ∘ w) (send z) = z)) ≤
        2 * (p.iid n).mean (fun w => miss (G (v ∘ w) (u ∘ w))) + δ := by
  let η := ε / 8
  have hη : 0 < η := by unfold η; positivity
  let h := cond p u (x ∘ v)
  let A := variance p (fun o => -surprise p (x ∘ v) u o) / η^2
  let B := fun i => variance p (surprise p (y i ∘ v) u) / η^2
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₀ : Tendsto (decay η) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity) (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hη))
  have hv : Tendsto (fun n : ℕ => ∑ i, (B i / n + decay η n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ =>
      ((tendsto_const_nhds (x := B i)).div_atTop ht).add h₀
  have hlim := (((tendsto_const_nhds (x := A)).div_atTop ht).add (hv.const_mul 2)).add h₀
  have rate := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht).eventually_lt_const
    (show 0 < ε/2 by positivity)
  filter_upwards [eventually_gt_atTop 0,rate,hlim.eventually_lt_const (by simpa using hd :
    0 + 2 * 0 + 0 < δ)] with n hn r t
  intro G
  obtain ⟨b,a,br,b₁,b₂⟩ := thresholds hη hh hn
  let lo := (2:ℝ)^(-(n:ℝ)*(h-η))
  let hi := (2:ℝ)^(-(n:ℝ)*(H+η))
  let k := rule p u (x ∘ v) (n := n)
  let q := fun i => rule p u (y i ∘ v) (n := n)
  let c := a.alpha / ↑(2^b:ℕ) / hi
  obtain ⟨f,e,hs⟩ := a.step (p.iid n) (fun w => x ∘ v ∘ w) k
    (fun i w => q i (y i ∘ v ∘ w)) lo hi (by unfold lo; positivity)
    (by unfold hi; positivity) (fun w => G (v ∘ w))
  refine ⟨b,e,a.index f,fun i z => Param.read f (q i z),?_,hs.trans ?_⟩
  · unfold η at br; linarith only [br,r]
  let F := fun (w : Word V n) (z : Word U n) => miss ((k (x ∘ w)).p z ≤ lo) +
    2 * (miss (G w z) + ∑ i, (miss (hi ≤ (q i (y i ∘ w)).p z) + c))
  have ht' := channel_word p v u (p.given u (x ∘ v) ∘ x) markov F
  refine le_trans (add_le_add ht'.symm.le b₁) ?_
  unfold F
  rw [Law.mean_add,Law.mean_scale,Law.mean_add,Law.mean_sum]
  have hh' : (∑ i, (p.iid n).mean (fun w =>
      miss (hi ≤ (q i (y i ∘ v ∘ w)).p (u ∘ w)) + c)) ≤ ∑ i, (B i / n + decay η n) := by
    apply sum_le_sum
    intro i _
    rw [Law.mean_add,Law.mean_const]
    exact add_le_add (high_tail _ _ _ hη (hy i) hn) b₂
  have hl : (p.iid n).mean (fun w => miss ((k (x ∘ v ∘ w)).p (u ∘ w) ≤ lo)) ≤ A / n :=
    low_tail _ _ _ hη hn
  refine le_trans (add_le_add (add_le_add hl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hh') (by norm_num : (0:ℝ) ≤ 2))) le_rfl) ?_
  linarith only [t]

end HB.Hash
