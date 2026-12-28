module
public import HB.Direct
public import HB.Repeat

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB.Groups
variable {I G X Ω R : Type} {Y A : I → Type} [Fintype Ω] [∀ i, Fintype (Y i)]
  [Fintype G] {s : Problem I Ω X Y A} {B : G → Type}
  (parts : ∀ g, Group s (B g) R)

namespace Broadcast
variable {n : ℕ}
  (l : ∀ g, Block (B g) R (fun b => Y ((parts g).index b))
    (fun b => A ((parts g).index b)) n)
  (e : Sigma B ≃ I) (he : ∀ g b, e ⟨g,b⟩ = (parts g).index b)

def join : (∀ g, Fin (2^(l g).bits)) ≃ Fin (2^∑ g, (l g).bits) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_pi,Fintype.card_fin,Finset.prod_congr rfl
    (fun i _ => Fintype.card_fin _),Finset.prod_pow_eq_pow_sum])

def align (p : Sigma B) (z : ∀ g, Fin (2^(l g).bits)) (i : I) (h : (parts p.1).index p.2 = i) :
    Word (Y i) n → Word (A i) n := h ▸ (l p.1).decode p.2 (z p.1)

include he in
def read (i : I) (z : ∀ g, Fin (2^(l g).bits)) : Word (Y i) n → Word (A i) n := by
  let p := e.symm i
  have h : (parts p.1).index p.2 = i := (he _ _).symm.trans (e.apply_symm_apply i)
  exact align parts l p z i h

omit [Fintype G] in
theorem read_at (g : G) (b : B g) (z : ∀ g, Fin (2^(l g).bits)) :
    read parts l e he ((parts g).index b) z = (l g).decode b (z g) := by
  have h : e.symm ((parts g).index b) = ⟨g,b⟩ := by rw [← he,e.symm_apply_apply]
  have t (p : Sigma B) (hp : p = ⟨g,b⟩) (h' : (parts p.1).index p.2 = (parts g).index b) :
      align parts l p z _ h' = (l g).decode b (z g) := by subst p; rfl
  exact t _ h ((he _ _).symm.trans (e.apply_symm_apply _))

include he in
def code : Block I X Y A n :=
  ⟨∑ g, (l g).bits, fun w => join parts l (fun g => (l g).encode ((parts g).part ∘ w)),
    fun i m => read parts l e he i ((join parts l).symm m)⟩

theorem exact_point :
    blockPoint s (code parts l e he) =
    combine (fun g => blockPoint (parts g).problem (l g)) e := by
  apply Prod.ext
  · change (↑(∑ g, (l g).bits) : ℝ) / n = ∑ g, ((l g).bits : ℝ) / n
    rw [Nat.cast_sum,sum_div]
  · funext i
    obtain ⟨⟨g,b⟩,rfl⟩ := e.surjective i
    simp only [combine]
    rw [e.symm_apply_apply]
    simp only [he,blockPoint,code,Equiv.symm_apply_apply,
      read_at,Group.localLoss]
    rfl

end Broadcast

variable (e : Sigma B ≃ I) (he : ∀ g b, e ⟨g,b⟩ = (parts g).index b)
include he

theorem simultaneous (z : ∀ g, Point (B g))
    (h : ∀ g, z g ∈ achievable (parts g).problem) :
    combine z e ∈ achievable s := by
  choose b hb hc using fun g => at_multiple (parts g).problem (z g) (h g)
  let m := ∏ g, b g
  have hm : 0 < m := prod_pos fun g _ => hb g
  choose c ht using fun g => hc g m hm (dvd_prod_of_mem b (mem_univ g))
  refine ⟨_,⟨m,hm,Broadcast.code parts c e he,rfl⟩,?_⟩
  rw [Broadcast.exact_point]
  exact ⟨sum_le_sum fun g _ => (ht g).1,fun i => (ht (e.symm i).1).2 (e.symm i).2⟩


theorem simultaneous_closed (z : ∀ g, Point (B g))
    (h : ∀ g, z g ∈ operationalRegion (parts g).problem) :
    combine z e ∈ operationalRegion s := by
  let F := fun t : ∀ g, Point (B g) => combine t e
  have hf : Continuous F := by
    unfold F combine
    apply Continuous.prodMk
    · fun_prop
    · apply continuous_pi; intro i; fun_prop
  let T := Set.univ.pi fun g => achievable (parts g).problem
  have hz : z ∈ closure T := by
    unfold T
    rw [closure_pi_set]
    exact Set.mem_univ_pi.mpr h
  refine hf.closure_preimage_subset _ (closure_mono ?_ hz)
  exact fun t ht => simultaneous parts e he t (Set.mem_univ_pi.mp ht)

variable [LinearOrder G]
theorem operational_upper (d : I → ℝ) :
    Rstar s d ≤ ∑ g, Rstar (parts g).problem (fun b => d ((parts g).index b)) := by
  let D := fun g b => d ((parts g).index b)
  let T := fun g => {r : ℝ // (r,D g) ∈ operationalRegion (parts g).problem}
  refine sum_infimum (T := T) (fun _ r => r.val)
    (fun g => Rstar_nonnegative (parts g).problem (D g)) (Rstar s d) ?_
  intro z
  rw [← EReal.coe_finsetSum]
  have hz := simultaneous_closed parts e he (fun g => ((z g).val,D g)) (fun g => (z g).property)
  have eq : combine (fun g => ((z g).val,D g)) e = (∑ g, (z g).val,d) := by
    refine Prod.ext rfl ?_
    funext i
    change d ((parts (e.symm i).1).index (e.symm i).2) = d i
    rw [← he]
    exact congrArg d (e.apply_symm_apply _)
  rw [eq] at hz
  exact iInf_le_of_le (⟨_,hz⟩ : {r : ℝ // (r,d) ∈ operationalRegion s}) le_rfl

end HB.Groups
