module
public import HB.Lower
public import HB.Replacement

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Converse
variable {X Y S : Type} [Fintype X] [Nonempty X] [Fintype Y] [Fintype S]
  (y a : Bool → X → Y) (r : Law S) (f : Bool → Y → S → Y)

def noisy : Problem Bool (X × S) X (fun _ => Y) (fun _ => Y) :=
  ⟨independent (uniform X) r,Prod.fst,fun i z => f i (y i z.1) z.2,
   fun i => hamming (a i),hamming_family_nonneg a⟩

open Channel
theorem clean_le_noisy (d : Bool → ℝ) :
    L (source y a) d ≤ L (noisy y a r f) d := by
  rw [pair_identity,pair_identity]
  apply boundary_anti
  apply region_mono
  rintro _ ⟨K,W,P,ik,iw,ip,c,rfl⟩
  let p := uniform X
  let l := fun i t => (p.extend c.kernel).mean fun z =>
    hamming (a i) z.1 (c.decode i z.2 (f i (y i z.1) t))
  let _ : Nonempty S := ⟨r.some_pos.choose⟩
  choose b _ hb using fun i => exists_min_image univ (l i) univ_nonempty
  let c' : Common Bool X (fun _ => Y) (fun _ => Y) K W P :=
    ⟨c.kernel,c.w,c.priv,fun i k u => c.decode i k (f i u (b i)),by
      intro i k m h t; funext u; rw [c.localRule i k m h t]⟩
  refine ⟨_,⟨K,W,P,ik,iw,ip,c',rfl⟩,?_,?_⟩
  · apply add_le_add
    · apply sup'_le
      intro i _
      refine le_trans ?_ (le_sup' _ (mem_univ i))
      exact degrade p r c.kernel (c.w ∘ Prod.snd) (y i ∘ Prod.fst) (f i)
        (fun x _ => y i x) (by intros; rfl)
    · apply sum_le_sum
      intro i _
      exact degrade p r c.kernel (c.priv i ∘ Prod.snd) (fun z => (c.w z.2,y i z.1))
        (fun z t => (z.1,f i z.2 t)) (fun x z => (z.1,y i x)) (by intros; rfl)
  · intro i
    have h : l i (b i) ≤ r.mean (l i) := by
      rw [← r.mean_const (l i (b i))]
      exact r.mean_mono fun t => hb i t (mem_univ t)
    exact h.trans_eq (integrate p r c.kernel (fun z =>
      hamming (a i) z.1.1 (c.decode i z.2 (f i (y i z.1.1) z.1.2)))).symm

variable [Nonempty Y]

def pick (i : Bool) : Seed Y → Option Y := if i then Prod.snd else Prod.fst

def perturbed := noisy y a (seeds Y) (fun i u t => (pick i t).getD u)

theorem support (x : X) (v : Bool → Y) :
    ∃ z, 0 < (perturbed y a).law.p z ∧ (perturbed y a).x z = x ∧
      ∀ i, (perturbed y a).y i z = v i := by
  refine ⟨(x,some (v false),some (v true)),?_,rfl,fun i => ?_⟩
  · change 0 < 1 / (Fintype.card X : ℝ) * (eta / Fintype.card Y * (eta / Fintype.card Y))
    unfold eta
    positivity
  · cases i <;> rfl

theorem noisy_block {n : ℕ} (hn : 0 < n) (c : Block Bool X (fun _ => Y) (fun _ => Y) n)
    (i : Bool) : (blockPoint (perturbed y a) c).2 i ≤
      (blockPoint (source y a) c).2 i + n * eta := by
  have hp : (seeds Y).mean (fun t => flag (pick i t)) = eta := by
    cases i
    · exact seed_mean.1
    · exact seed_mean.2
  exact perturb (uniform X) (y i) (a i) (pick i) hp c.encode (c.decode i) hn

end HB.Converse
