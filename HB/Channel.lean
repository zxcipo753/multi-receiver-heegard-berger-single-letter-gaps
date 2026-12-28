module
public import HB.Reversal

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB
variable {X S K A B C : Type} [Fintype X] [Fintype S] [Fintype K]

def independent (p : Law X) (r : Law S) := p.extend (fun _ => r)

namespace Channel
variable (p : Law X) (r : Law S) (k : X → Law K)
abbrev Joint (X S K : Type) := (X × S) × K

def base (i : Joint X S K) : X × K := (i.1.1,i.2)
def joint := (independent p r).extend (fun i => k i.1)

theorem integrate (f : Joint X S K → ℝ) :
    (joint p r k).mean f = r.mean fun s => (p.extend k).mean fun a => f ((a.1,s),a.2) := by
  simp only [joint,independent,Law.extend,Law.mean,Fintype.sum_prod_type,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intros; ring

theorem forget (f : X × K → ℝ) :
    (joint p r k).mean (f ∘ base) = (p.extend k).mean f := by
  rw [integrate]
  exact r.mean_const ((p.extend k).mean f)

theorem factor (g : X × K → B) (d : B → S → C) (b : B) (c : C) :
    (joint p r k).mass (fun i => (g (base i),d (g (base i)) i.1.2)) (b,c) =
      (p.extend k).mass g b * r.mass (d b) c := by
  simp only [Law.mass,joint,independent,Law.extend,Fintype.sum_prod_type,base,
    sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro s _
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro v _
  by_cases h : g (a,v) = b
  · simp only [h,Prod.mk.injEq,eq_self,true_and,↓reduceIte]
    split <;> ring
  · simp [h]

theorem clean_cond (f : X × K → A) (g : X × K → B) (d : B → S → C) :
    cond (joint p r k) (f ∘ base) (fun i => (g (base i),d (g (base i)) i.1.2)) =
      cond (p.extend k) f g := by
  let q := joint p r k
  let u := fun i : Joint X S K => (g (base i),d (g (base i)) i.1.2)
  let v := fun a => (f a,g a)
  let z := fun i : Joint X S K => (v (base i),d (g (base i)) i.1.2)
  have e : H q (fun i => ((f ∘ base) i,u i)) = H q z := by
    apply H_congr
    intros
    simp [z,u,v,and_assoc]
  change H q _ - H q u = H (p.extend k) v - H (p.extend k) g
  rw [e]
  unfold H
  rw [← Law.mean_sub,← Law.mean_sub,← forget p r k]
  apply q.mean_congr
  intro i hi
  have ez := factor p r k v (fun a => d a.2) (v (base i)) (u i).2
  have eu := factor p r k g d (g (base i)) (u i).2
  let m := r.mass (d (g (base i))) (u i).2
  change q.mass z (z i) = (p.extend k).mass v (v (base i)) * m at ez
  change q.mass u (u i) = (p.extend k).mass g (g (base i)) * m at eu
  have nz := (q.mass_pos z i hi).ne'
  have nu := (q.mass_pos u i hi).ne'
  rw [ez] at nz
  rw [eu] at nu
  simp only [Function.comp_apply,ez,eu,lg,logb_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),
    logb_mul (left_ne_zero_of_mul nu) (right_ne_zero_of_mul nu)]
  ring

theorem swap_cmi (a : X → A) (b : X → B) (c : X → C) :
    cmi p a b c = cmi p b a c := by
  unfold cmi cond
  rw [H_congr p (f := fun i => (a i,b i,c i)) (g := fun i => (b i,a i,c i))
    (by intros; simp [and_left_comm])]
  ring

theorem degrade [Fintype A] [Fintype B] [Fintype C]
    (f : X × K → A) (g : X × K → B) (d : B → S → C)
    (recover : X → C → B) (h : ∀ a s, recover a.1 (d (g a) s) = g a) :
    cmi (p.extend k) Prod.fst f g ≤
      cmi (joint p r k) (Prod.fst ∘ base) (f ∘ base) (fun i => d (g (base i)) i.1.2) := by
  rw [swap_cmi,swap_cmi (joint p r k)]
  unfold cmi
  let y := fun i : Joint X S K => d (g (base i)) i.1.2
  let x := fun i : Joint X S K => (base i).1
  apply sub_le_sub
  · rw [← clean_cond p r k f g d]
    exact less_info _ _ (fun i => (g (base i),y i)) Prod.snd
  · rw [← clean_cond p r k f (fun a => (a.1,g a)) (fun b => d b.2)]
    apply le_of_eq
    apply cond_congr _ (fun _ _ => Iff.rfl)
    intro i j
    change (x i,y i) = (x j,y j) ↔ ((x i,g (base i)),y i) = ((x j,g (base j)),y j)
    simp only [Prod.mk.injEq]
    have eq (a : Joint X S K) : recover (x a) (y a) = g (base a) := h _ _
    rw [← eq i,← eq j]
    grind

end Channel
end HB
