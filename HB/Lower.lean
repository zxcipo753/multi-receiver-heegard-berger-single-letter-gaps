module
public import HB.Posterior
public import HB.Reversal
public import HB.SmallGroups

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB
theorem uniform_first {X V : Type} [Fintype X] [Nonempty X] [Fintype V]
    (k : X → Law V) : H ((uniform X).extend k) Prod.fst = lg (Fintype.card X) := by
  have hm (x : X) : ((uniform X).extend k).mass Prod.fst x = 1 / Fintype.card X := by
    rw [Law.mass, Fintype.sum_prod_type]
    simp [Law.extend,← mul_sum, sum_ite_irrel, Law.total,uniform]
  unfold H
  simp only [hm,one_div,lg,logb,log_inv,neg_div,neg_neg,Law.mean_const]

namespace Converse
variable {X Y K W P Ω : Type} [Fintype X] [Nonempty X] [Fintype Y] [Fintype Ω]
  (y a : Bool → X → Y)

def source : Problem Bool X X (fun _ => Y) (fun _ => Y) :=
  ⟨uniform X,id,y,fun i => hamming (a i),hamming_family_nonneg a⟩

def Post (p : Law X) := H p id + (H p (y false) + H p (y true)) / 2 -
    H p (fun z => (a false z,y false z)) - H p (fun z => (a true z,y true z))

omit [Nonempty X] [Fintype Y] in
theorem post_eq (p : Law X) : Post y a p =
    H p id - (H p (y false) + H p (y true)) / 2 -
      cond p (a false) (y false) - cond p (a true) (y true) := by
  unfold Post cond
  ring

variable [Fintype W]

omit [Fintype Y] in
theorem average (p : Law Ω) (x : Ω → X) (w : Ω → W)
    (v : ℝ) (hv : ∀ q, Post y a q ≤ v) :
    let g := fun i o => (w o,y i (x o))
    (cond p x (g false) + cond p x (g true)) / 2 -
      cond p (a false ∘ x) (g false) - cond p (a true ∘ x) (g true) ≤ v := by
  intro g
  have h := p.mean_le (f := fun o => Post y a (p.given x w (w o))) (fun _ => hv _)
  unfold Post at h
  rw [p.mean_sub,p.mean_sub,p.mean_add,p.mean_div,p.mean_add,
    ← cond_split p x w (fun _ => id),
    ← cond_split p x w (fun _ => y false),← cond_split p x w (fun _ => y true),
    ← cond_split p x w (fun _ z => (a false z,y false z)),
    ← cond_split p x w (fun _ z => (a true z,y true z))] at h
  have eq (i : Bool) :
      cond p x (g i) - 2 * cond p (a i ∘ x) (g i) =
        cond p x w + cond p (y i ∘ x) w - 2 * cond p (fun o => (a i (x o),y i (x o))) w := by
    have e : H p (fun o => (x o,g i o)) = H p (fun o => (x o,w o)) := by
      apply H_congr
      intro j k; simp [g]; grind
    have f : H p (fun o => (a i (x o),g i o)) =
        H p (fun o => ((a i (x o),y i (x o)),w o)) := by
      apply H_congr; intros; simp [g,and_assoc,and_left_comm,and_comm]
    have t : H p (fun o => (y i (x o),w o)) = H p (g i) := by
      apply H_congr; intros; simp [g,and_comm]
    simp only [cond,Function.comp_apply,e,f,t]
    ring
  have ef := eq false
  have et := eq true
  simp only [Function.comp_def,id] at ef et h ⊢
  linarith only [ef,et,h]

variable [Fintype K] [Fintype P] (c : Common Bool X (fun _ => Y) (fun _ => Y) K W P)

omit [Fintype X] [Fintype W] [Fintype P] [Fintype Y] in
theorem factor (i : Bool) : ∃ f : P × W × Y → Y, ∀ k t,
    f (c.priv i k,c.w k,t) = c.decode i k t := by
  let k₀ := (c.kernel (Classical.arbitrary X)).some_pos.choose
  let f := fun z : P × W × Y =>
    if h : ∃ k, c.priv i k = z.1 ∧ c.w k = z.2.1 then c.decode i h.choose z.2.2
    else c.decode i k₀ z.2.2
  refine ⟨f,fun k t => ?_⟩
  dsimp [f]
  split
  · rename_i h
    exact congrFun (c.localRule i _ _ h.choose_spec.2 h.choose_spec.1) _
  · rename_i h
    exact (h ⟨k,rfl,rfl⟩).elim

theorem generator (v D : ℝ) (hv : ∀ q, Post y a q ≤ v) :
    lg (Fintype.card X) - lg (Fintype.card Y) - v - 2 * penalty (Fintype.card Y) D ≤
      commonCost (source y a) c + D * ∑ i, errors (source y a) c.kernel c.decode i := by
  let s := source y a
  let p := jointLaw s c.kernel
  let x := @Prod.fst X K
  let w := c.w ∘ (@Prod.snd X K)
  let u := fun i => c.priv i ∘ (@Prod.snd X K)
  let g := fun i o => (w o,y i (x o))
  let m := fun i => cmi p x w (y i ∘ x)
  let M := univ.sup' univ_nonempty m
  let r := fun i => cmi p x (u i) (g i)
  let e := errors s c.kernel c.decode
  have hm (i) : lg (Fintype.card X) - lg (Fintype.card Y) - cond p x (g i) ≤ M := by
    refine le_trans ?_ (le_sup' m (mem_univ i))
    apply sub_le_sub _ le_rfl
    have h : H p (fun o => (x o,y i (x o))) = lg (Fintype.card X) := by
      refine Eq.trans ?_ (uniform_first c.kernel)
      apply H_congr; intros; simp [x]; grind
    exact sub_le_sub h.ge (entropy_cap p (y i ∘ x))
  have hp (i) : cond p (a i ∘ x) (g i) ≤ r i + D * e i + penalty (Fintype.card Y) D := by
    obtain ⟨f,hf⟩ := factor c i
    have t := private_rate p x (a i) (g i) (u i) f D
    simp only [u,g,w,Function.comp_apply,hf] at t
    exact t
  have h := average y a p x w v hv
  change (cond p x (g false) + cond p x (g true)) / 2 -
    cond p (a false ∘ x) (g false) - cond p (a true ∘ x) (g true) ≤ v at h
  change _ ≤ M + ∑ i, r i + D * ∑ i, e i
  rw [Fintype.sum_bool,Fintype.sum_bool]
  linarith only [h,hm true,hm false,hp true,hp false]

theorem lower (v D : ℝ) (hv : ∀ q, Post y a q ≤ v) (hD : 0 ≤ D) (d : Bool → ℝ) :
    ((lg (Fintype.card X) - lg (Fintype.card Y) - v - 2 * penalty (Fintype.card Y) D -
      D * ∑ i, d i : ℝ) : EReal) ≤ L (source y a) d := by
  let b := lg (Fintype.card X) - lg (Fintype.card Y) - v - 2 * penalty (Fintype.card Y) D
  have h : region (commonPoints (source y a)) ⊆ {z : Point Bool | b ≤ z.1 + D * ∑ i, z.2 i} := by
    apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
    apply convexHull_min
    · rintro z ⟨_,⟨K,W,P,ik,iw,ip,c,rfl⟩,hz⟩
      exact (generator y a c v D hv).trans (add_le_add hz.1
        (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hz.2 i) hD))
    · intro u hu t ht α β ha hb hab
      have h' := add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left ht hb)
      change b ≤ α * u.1 + β * t.1 + D * ∑ i, (α * u.2 i + β * t.2 i)
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      change α * b + β * b ≤ α * (u.1 + D * ∑ i, u.2 i) + β * (t.1 + D * ∑ i, t.2 i) at h'
      rw [← add_mul,hab,one_mul] at h'
      exact h'.trans_eq (by ring)
  rw [pair_identity]
  apply le_iInf
  intro r
  exact EReal.coe_le_coe_iff.mpr (sub_le_iff_le_add.mpr (h r.property))

end Converse
end HB
