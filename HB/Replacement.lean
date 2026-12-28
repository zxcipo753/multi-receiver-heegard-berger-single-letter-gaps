module
public import HB.Channel

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB
variable {X Y S : Type} [Fintype X] [Fintype S] {n : ℕ}

theorem independent_mean (p : Law X) (r : Law S) (f : X → S → ℝ) :
    (independent p r).mean (fun i => f i.1 i.2) = p.mean (fun i => r.mean (f i)) := by
  simp only [Law.mean,independent,Law.extend,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem independent_iid (p : Law X) (r : Law S) (f : Word X n → ℝ) :
    ((independent p r).iid n).mean (fun w => f (Prod.fst ∘ w)) = (p.iid n).mean f := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => S)
  calc
    _ = (independent (p.iid n) (r.iid n)).mean (fun i => f i.1) := by
      apply Fintype.sum_equiv e
      intro w
      simp only [Law.iid,independent,Law.extend,prod_mul_distrib]
      rfl
    _ = _ := by rw [independent_mean _ _ (fun x _ => f x)]; simp

def eta : ℝ := 1 / ((2 : ℕ) : ℝ)^192

def replMass (Y : Type) [Fintype Y] (y : Option Y) : ℝ :=
  match y with | none => 1 - eta | some _ => eta / Fintype.card Y

theorem replMass_nn (Y : Type) [Fintype Y] (y : Option Y) : 0 ≤ replMass Y y := by
  cases y
  · norm_num [replMass, eta]
  · change 0 ≤ eta / (Fintype.card Y : ℝ)
    unfold eta
    positivity

theorem replMass_total (Y : Type) [Fintype Y] [Nonempty Y] : ∑ y, replMass Y y = 1 := by
  rw [Fintype.sum_option]
  simp [replMass, mul_div_cancel₀ _ (by positivity : (Fintype.card Y : ℝ) ≠ 0)]

def repl (Y : Type) [Fintype Y] [Nonempty Y] : Law (Option Y) :=
  ⟨replMass Y, replMass_nn Y, replMass_total Y⟩

abbrev Seed (Y : Type) := Option Y × Option Y

def use₁ (y : Y) (s : Seed Y) := s.1.getD y
def use₂ (y : Y) (s : Seed Y) := s.2.getD y

variable [Fintype Y] [Nonempty Y]

def seeds (Y : Type) [Fintype Y] [Nonempty Y] := independent (repl Y) (repl Y)

def flag (o : Option Y) : ℝ := if o = none then 0 else 1

theorem flag_mean : (repl Y).mean flag = eta := by
  rw [Law.mean,Fintype.sum_option]
  simp [flag,repl,replMass,mul_div_cancel₀ _ (by positivity : (Fintype.card Y : ℝ) ≠ 0)]

theorem seed_mean :
    (seeds Y).mean (fun i => flag i.1) = eta ∧
    (seeds Y).mean (fun i => flag i.2) = eta := by
  unfold seeds
  rw [independent_mean _ _ (fun i _ => flag i),independent_mean _ _ (fun _ i => flag i)]
  simp [flag_mean]

theorem perturb (p : Law X) (y a : X → Y) (f : Seed Y → Option Y)
    (hf : (seeds Y).mean (fun i => flag (f i)) = eta)
    {b : ℕ} (enc : Word X n → Fin (2^b)) (dec : Fin (2^b) → Word Y n → Word Y n) (hn : 0 < n) :
    ((independent p (seeds Y)).iid n).mean (fun w => ∑ i, hamming a (w i).1
      (dec (enc (Prod.fst ∘ w)) (fun j => (f (w j).2).getD (y (w j).1)) i)) / n ≤
    (p.iid n).mean (fun w => ∑ i, hamming a (w i) (dec (enc w) (y ∘ w) i)) / n + n * eta := by
  let q := independent p (seeds Y)
  let loss := fun w : Word X n => ∑ i, hamming a (w i) (dec (enc w) (y ∘ w) i)
  let c := fun w : Word (X × Seed Y) n => ∑ j, flag (f (w j).2)
  have count : (q.iid n).mean c = n * eta := by
    have h : q.mean (fun j => flag (f j.2)) = eta := by
      rw [independent_mean _ _ (fun _ i => flag (f i))]
      simp [hf]
    unfold c
    rw [Law.mean_sum (q.iid n) (fun j w => flag (f (w j).2))]
    simp [q.iid_one (fun i => flag (f i.2)),h]
  apply le_trans (div_le_div_of_nonneg_right ((q.iid n).mean_mono
    (g := fun w => loss (Prod.fst ∘ w) + n * c w) ?_) (by positivity))
  · rw [Law.mean_add,independent_iid p (seeds Y) loss]
    have e : (q.iid n).mean (fun w => (n : ℝ) * c w) = n * ((q.iid n).mean c) := by
      unfold Law.mean; rw [mul_sum]
      apply sum_congr rfl; intros; ring
    rw [e,count,add_div,mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)]
  · intro w
    have pos (i : Fin n) : 0 ≤ flag (f (w i).2) := by unfold flag; split <;> norm_num
    by_cases h : ∀ j, f (w j).2 = none
    · have eq : (fun j => (f (w j).2).getD (y (w j).1)) = y ∘ (Prod.fst ∘ w) := by
        funext j; rw [h]; rfl
      rw [eq]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg fun i _ => pos i))
    push Not at h
    obtain ⟨j,hj⟩ := h
    have hc : 1 ≤ c w := by
      have t := single_le_sum (f := fun i => flag (f (w i).2)) (fun i _ => pos i) (mem_univ j)
      unfold c
      simpa only [flag,hj,↓reduceIte] using t
    apply le_trans _ (le_add_of_nonneg_left (show 0 ≤ loss (Prod.fst ∘ w) by
      apply sum_nonneg; intro i _; unfold hamming; split <;> norm_num))
    have he : (n : ℝ) * c w = ∑ _ : Fin n, c w := by simp
    rw [he]
    apply sum_le_sum
    intro i _
    unfold hamming
    split <;> linarith

end HB
