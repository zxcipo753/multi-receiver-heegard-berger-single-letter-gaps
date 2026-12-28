module
public import HB.Lower

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Converse
variable {E N : Type} [Fintype E] [Nonempty E] [Fintype N] [Nonempty N]
  (q : Bool → E → N) (a : Bool → E → N)

def relation (u v b c : N) := ∃ z, q false z = u ∧ q true z = v ∧ a false z = b ∧ a true z = c

def identifies := Function.Injective (fun z => ((q false z,q true z),(a false z,a true z)))

omit [Nonempty E] in
theorem table_post (h : identifies q a) (p : Law E) :
    Post q a p ≤ lg (rho (relation q a)) := by
  rw [post_eq]
  exact posterior_bound _ _ _ _ _ (fun z => ⟨z,rfl,rfl,rfl,rfl⟩) h p

variable (Q : Bool → Bool → E → N)
def obs (i : Bool) (x : Bool × E) := (x.1,Q i x.1 x.2)
def ans (i : Bool) (x : Bool × E) := (!x.1,Q i (!x.1) x.2)
def orient (t : Bool) (i : Bool) := Q i t

omit [Fintype N] [Nonempty N] in
theorem tagged_post (p : Law (Bool × E)) (v : ℝ)
    (h : ∀ t r, Post (orient Q t) (orient Q (!t)) r ≤ v) :
    Post (obs Q) (ans Q) p ≤ v := by
  let x := @Prod.snd Bool E
  let w := @Prod.fst Bool E
  let R := fun z => p.given x w (w z)
  have t := p.mean_le (f := fun z => Post (orient Q (w z)) (orient Q (!(w z))) (R z))
    (fun z => h (w z) _)
  unfold Post orient R at t
  rw [p.mean_sub,p.mean_sub,p.mean_add,p.mean_div,p.mean_add,
    ← cond_split p x w (fun _ => id),
    ← cond_split p x w (Q false),← cond_split p x w (Q true),
    ← cond_split p x w (fun b z => (Q false (!b) z,Q false b z)),
    ← cond_split p x w (fun b z => (Q true (!b) z,Q true b z))] at t
  have ex : cond p (fun z => id (x z)) w = H p id - H p w := by
    apply congrArg (· - H p w)
    apply H_congr
    rintro ⟨b,u⟩ ⟨c,v⟩
    simp [x,w,and_comm]
  have ey (i) : cond p (fun z => Q i (w z) (x z)) w = H p (obs Q i) - H p w := by
    apply congrArg (· - H p w)
    apply H_congr
    rintro ⟨b,u⟩ ⟨c,v⟩
    simp [x,w,obs,and_comm]
  have ea (i) : cond p (fun z => (Q i (!(w z)) (x z),Q i (w z) (x z))) w =
      H p (fun z => (ans Q i z,obs Q i z)) - H p w := by
    apply congrArg (· - H p w)
    apply H_congr
    rintro ⟨b,u⟩ ⟨c,v⟩
    simp [x,w,obs,ans]
    tauto
  rw [ex,ey,ey,ea,ea] at t
  unfold Post
  linarith only [t]

theorem tagged_table_post (p : Law (Bool × E)) (v : ℝ)
    (h : ∀ t, identifies (orient Q t) (orient Q (!t)))
    (hn : ∀ t, lg (rho (relation (orient Q t) (orient Q (!t)))) ≤ v) :
    Post (obs Q) (ans Q) p ≤ v :=
  tagged_post Q p v fun t r => (table_post _ _ (h t) r).trans (hn t)

end HB.Converse
