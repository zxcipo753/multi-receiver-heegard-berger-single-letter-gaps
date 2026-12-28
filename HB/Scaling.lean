module
public import HB.Enlarge
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Family
open Groups Function

variable {Ω I X Y A Z : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype I] [Nonempty I] (s : Problem I Ω X (fun _ => Y) (fun _ => A))
    {n c : ℕ} [NeZero n] (F : Type) [Fintype F] [Nonempty F] (copy : Y → Z) (v : A)

abbrev Index (I : Type) (n c : ℕ) := (Fin n × I) ⊕ Fin c
def many (n c : ℕ) [NeZero n] :=
  pad (copies s n) (Fin c) F (0,Classical.arbitrary I) copy v

def slice (d : Index I n c → ℝ) (g : Fin n) (i : I) := d (.inl (g,i))

omit [NeZero n] in
theorem sum_value (r : ℝ) : (∑ _ : Fin n, (r:EReal)) = ((n*r : ℝ) : EReal) := by
  rw [← EReal.coe_finsetSum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

variable [Fintype Z]

omit [Fintype Z] in
theorem upper_many (d : Index I n c → ℝ) (hd : 0 ≤ d) (b : ℝ)
    (h : ∀ g, Rstar s (slice d g) ≤ (b : EReal)) :
    Rstar (many s F copy v n c) d ≤ ((n*b:ℝ) : EReal) := by
  refine (pad_rate _ _ _ _ _ _ d hd).trans ((copies_bounds s (d ∘ Sum.inl)).1.trans ?_)
  rw [← sum_value]
  exact sum_le_sum fun g _ => h g

theorem lower_many (d : Index I n c → ℝ) (hd : 0 ≤ d) (b : ℝ)
    (h : ∀ g, Rstar s (slice d g) ≤ (b : EReal)) (a : Fin n → ℝ)
    (ha : ∀ g, (a g : EReal) ≤ L s (slice d g) - Rstar s (slice d g)) :
    ((∑ g, a g : ℝ) : EReal) ≤ L (many s F copy v n c) d - Rstar (many s F copy v n c) d := by
  have ht := (upper_many s F copy v d hd b h).trans_lt (EReal.coe_lt_top _)
  have hb := EReal.bot_lt_zero.trans_le (Rstar_nonnegative (many s F copy v n c) d)
  rw [EReal.le_sub_iff_add_le (.inl hb.ne') (.inl ht.ne),EReal.coe_finsetSum]
  refine le_trans (add_le_add le_rfl ((pad_rate _ _ _ _ _ _ d hd).trans
    (copies_bounds s (d ∘ Sum.inl)).1)) ?_
  rw [← sum_add_distrib]
  refine le_trans (sum_le_sum ?_) ((copies_bounds s (d ∘ Sum.inl)).2.trans
    (pad_list _ _ _ _ _ _ d))
  intro g _
  exact (EReal.le_sub_iff_add_le (.inl (EReal.bot_lt_zero.trans_le
    (Rstar_nonnegative s (slice d g))).ne') (.inl ((h g).trans_lt (EReal.coe_lt_top _)).ne)).mp (ha g)

theorem strict_many (d : Index I n c → ℝ) (hd : 0 ≤ d) (b a : ℝ)
    (h : ∀ g, Rstar s (slice d g) ≤ (b : EReal) ∧
     (a:EReal) < L s (slice d g) - Rstar s (slice d g)) :
    Rstar (many s F copy v n c) d ≤ ((n*b:ℝ) : EReal) ∧
    ((n*a : ℝ) : EReal) < L (many s F copy v n c) d - Rstar (many s F copy v n c) d := by
  have hb := fun g => (h g).1
  refine ⟨upper_many s F copy v d hd b hb,?_⟩
  have mid (g : Fin n) : ∃ x : ℝ, a < x ∧ (x:EReal) ≤ L s (slice d g) - Rstar s (slice d g) := by
    obtain ⟨x,hx,hy⟩ := exists_between (h g).2
    have e := EReal.coe_toReal (hy.trans_le le_top).ne ((EReal.bot_lt_coe _).trans hx).ne'
    exact ⟨x.toReal,EReal.coe_lt_coe_iff.mp (hx.trans_eq e.symm),e.le.trans hy.le⟩
  choose u hu hv using mid
  refine lt_of_lt_of_le ?_ (lower_many s F copy v d hd b hb u hv)
  rw [EReal.coe_lt_coe_iff]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_lt_sum_of_nonempty univ_nonempty (fun g _ => hu g)

end HB.Family
