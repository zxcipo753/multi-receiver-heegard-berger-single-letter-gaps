module
public import HB.ChannelWord
public import HB.Operational

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Topology
namespace HB.Groups.Group
variable {I Ω X B R : Type} {Y A : I → Type} [Fintype Ω] [∀ i, Fintype (Y i)]
  {s : Problem I Ω X Y A} (g : Group s B R) {b n m : ℕ} (c : Block I X Y A b)

def channel (i : B) := (g.localSide i).choose
def wordX (w : Word Ω b) := g.problem.x ∘ w
def message (s : Problem I Ω X Y A) (c : Block I X Y A b) (w : Word Ω b) := c.encode (s.x ∘ w)

def wordLoss (i : B) (u : Word R b) (v : Fin (2^c.bits)) (y : Word (Y (g.index i)) b) :=
  (∑ j, g.cost i (u j) (c.decode (g.index i) v y j)) / (b:ℝ)

def expected (i : B) (u : Word R b) (v : Fin (2^c.bits)) :=
  (Law.vector (g.channel i ∘ u)).mean (g.wordLoss c i u v)

theorem expected_nonneg (i : B) (u : Word R b) (v : Fin (2^c.bits)) :
    0 ≤ g.expected c i u v := by
  unfold expected
  rw [← (Law.vector (g.channel i ∘ u)).mean_const 0]
  exact Law.mean_mono _ fun _ => div_nonneg (sum_nonneg fun _ _ => g.positive _ _ _) (by positivity)

def localCode (enc : Word (Word R b) n → Fin (2^m))
    (dec : Fin (2^m) → Word (Fin (2^c.bits)) n) :
    Block B R (fun i => Y (g.index i)) (fun i => A (g.index i)) (n*b) where
  bits := m
  encode w := enc (block w)
  decode i v y j :=
    let t := finProdFinEquiv.symm j
    c.decode (g.index i) (dec v t.1) (block y t.1) t.2

variable [Fintype X] [Fintype R]

omit [Fintype R] in
theorem global_error (i : B) :
    (s.law.iid b).mean (fun w => g.expected c i (g.wordX w) (message s c w)) =
      (blockPoint s c).2 (g.index i) := by
  let f := fun (u : Word X b) => g.wordLoss c i (g.part ∘ u) (c.encode u)
  have h := channel_word s.law s.x (s.y (g.index i)) (g.channel i ∘ g.part)
    (g.localSide i).choose_spec f
  refine h.symm.trans ?_
  simp only [blockPoint,Group.localLoss,Law.mean_div,f,wordLoss,Function.comp_apply]

omit [Fintype X] in
theorem local_error (enc : Word (Word R b) n → Fin (2^m))
    (dec : Fin (2^m) → Word (Fin (2^c.bits)) n) (i : B) :
    (blockPoint g.problem (g.localCode c enc dec)).2 i =
      ((s.law.iid b).iid n).mean (fun w => ∑ t,
        g.expected c i (g.wordX (w t)) (dec (enc (g.wordX ∘ w)) t)) / n := by
  let y := s.y (g.index i)
  let x := g.problem.x
  have h (f : R → Y (g.index i) → ℝ) :
      s.law.mean (fun o => f (x o) (y o)) =
        s.law.mean (fun o => (g.channel i (x o)).mean (f (x o))) :=
    (g.localSide i).choose_spec (fun a => f (g.part a))
  let l := fun (t : Fin n) (u : Word (Word R b) n) => g.wordLoss c i (u t) (dec (enc u) t)
  have a := channel_sum (s.law.iid b) (fun w => x ∘ w) (fun w => y ∘ w)
    (fun u => Law.vector (g.channel i ∘ u)) (channel_word _ _ _ _ h) l
  refine Eq.trans ?_ (congrArg (· / (n:ℝ)) a)
  rw [← regroup]
  simp only [blockPoint,problem,Nat.cast_mul,← Law.mean_div]
  apply Law.mean_congr
  intro w _
  rw [← Equiv.sum_comp (finProdFinEquiv (m := n) (n := b)),Fintype.sum_prod_type]
  unfold l wordLoss
  rw [← sum_div,← div_mul_eq_div_div,mul_comm (b:ℝ)]
  simp only [localCode,Equiv.symm_apply_apply]
  rfl

def info (g : Group s B R) (c : Block I X Y A b) :=
  (H (s.law.iid b) g.wordX - cond (s.law.iid b) g.wordX (message s c)) / b

variable [Fintype B]
theorem projected_code (hb : 0 < b) (d : B → ℝ) (hd : ∀ i, (blockPoint s c).2 (g.index i) ≤ d i) :
    (g.info c,d) ∈ operationalRegion g.problem := by
  let D := B × Word R b × Fin (2^c.bits)
  let l := fun v : D => g.expected c v.1 v.2.1 v.2.2
  let M := ∑ v, l v
  have hn (v) : 0 ≤ l v := g.expected_nonneg c _ _ _
  have hm : 0 ≤ M := sum_nonneg fun v _ => hn v
  have hu (i u v) : g.expected c i u v ≤ M := single_le_sum (fun t _ => hn t) (mem_univ (i,u,v))
  let F : ℝ → Point B := fun ε => (g.info c + 3*ε/b,fun i => d i + ε + M*ε)
  have hf : Continuous F := by unfold F; fun_prop
  have eq : F 0 = (g.info c,d) := by simp [F]
  rw [← eq]
  refine mem_closure_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto F (𝓝[>] 0) (𝓝 (F 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨n,m,enc,dec,hp,rate,loss⟩ := Typical.compress (s.law.iid b) g.wordX (message s c)
    (g.expected c) (g.expected_nonneg c) M hm hu ε hε
  refine ⟨_,⟨n*b,Nat.mul_pos hp hb,g.localCode c enc dec,rfl⟩,?_,fun i => ?_⟩
  · change (m:ℝ) / (↑(n*b : ℕ) : ℝ) ≤ g.info c + 3*ε/b
    rw [Nat.cast_mul,div_mul_eq_div_div,info,← add_div]
    exact div_le_div_of_nonneg_right rate (by positivity)
  · exact (g.local_error c enc dec i).le.trans ((loss i).trans
      (add_le_add (add_le_add ((g.global_error c i).le.trans (hd i)) le_rfl) le_rfl))

end HB.Groups.Group
