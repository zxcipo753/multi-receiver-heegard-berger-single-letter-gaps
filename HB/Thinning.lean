module
public import HB.Typical

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace HB.Hash
variable {U A : Type} [Fintype U] [Fintype A] {m : ℕ}

theorem two (p : Law A) (i j : U) (hne : i ≠ j) (f : A → A → ℝ) :
    (Law.vector (fun _ : U => p)).mean (fun h => f (h i) (h j)) =
      p.mean (fun a => p.mean (f a)) := by
  let q := Law.vector (fun _ : U => p)
  let u := fun z : A × (U → A) => (z.2 i,Function.update z.2 i z.1)
  have inv : Function.Involutive u := by intro z; simp [u]
  let e : A × (U → A) ≃ A × (U → A) := ⟨u,u,inv,inv⟩
  let r := p.extend (fun _ => q)
  have h (z) : r.p z = r.p (e z) := by
    change p.p z.1 * (∏ k, p.p (z.2 k)) =
      p.p (z.2 i) * ∏ k, p.p (Function.update z.2 i z.1 k)
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun k => p.p (Function.update z.2 i z.1 k)) (mem_univ i)]
    rw [Function.update_self,mul_left_comm]
    congr 2
    exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
  have eq : r.mean (fun z => f z.1 (z.2 j)) = r.mean (fun z => f (z.2 i) (z.2 j)) := by
    apply Fintype.sum_equiv e
    intro z
    rw [h z]
    simp only [show e z = u z from rfl,u,Function.update_self,Function.update_of_ne hne.symm]
  unfold r at eq
  rw [extend_mean,extend_mean] at eq
  refine Eq.trans (p.mean_const (q.mean fun h => f (h i) (h j))).symm (eq.symm.trans ?_)
  exact p.mean_congr fun a _ => Law.marginal_mean (fun _ : U => p) j (f a)

structure Param (m : ℕ) where
  alpha : ℝ
  pos : 0 < alpha
  cap : alpha ≤ 1
  size : 0 < m

namespace Param
variable (a : Param m)

def coin : Law (Option (Fin m)) where
  p z := match z with
    | none => 1 - a.alpha
    | some _ => a.alpha / m
  nonneg z := by
    cases z
    · exact sub_nonneg.mpr a.cap
    · exact div_nonneg a.pos.le (by positivity)
  total := by
    rw [Fintype.sum_option]
    have h := a.size
    simp [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]

def book (U : Type) [Fintype U] := Law.vector (fun _ : U => a.coin)

def weight (z : Option (Fin m)) : ℝ := if z = none then 0 else 1 / a.alpha

theorem nonneg (z) : 0 ≤ a.weight z := by
  have h := a.pos; unfold weight; split <;> positivity

theorem moment (i : U) :
    (a.book U).mean (fun h => a.weight (h i)) = 1 := by
  rw [book,Law.marginal_mean _ _ a.weight]
  have h := a.size
  have p := a.pos
  rw [Law.mean,Fintype.sum_option]
  simp [coin,weight]
  field_simp

theorem second (i j : U) :
    (a.book U).mean (fun h => a.weight (h i) * a.weight (h j)) =
      if i = j then 1 / a.alpha else 1 := by
  by_cases he : i = j
  · subst j
    have h (z) : a.weight z * a.weight z = (1/a.alpha) * a.weight z := by
      unfold weight; split <;> simp
    simp only [h,Law.mean_scale,moment,mul_one,↓reduceIte]
  · have hm : a.coin.mean a.weight = 1 :=
      (Law.marginal_mean (fun _ : U => a.coin) i a.weight).symm.trans (a.moment i)
    rw [book,two a.coin i j he (fun u v => a.weight u * a.weight v)]
    simp [Law.mean_scale,hm,he]

theorem collision (i j : U) (h : i ≠ j) :
    (a.book U).mean (fun f => a.weight (f i) * (if f j = f i then 1 else 0)) =
    a.alpha / m := by
  rw [book,two a.coin i j h (fun u v => a.weight u * (if v = u then 1 else 0))]
  have e (z) : a.coin.mean (fun v => a.weight z * (if v = z then 1 else 0)) =
      (a.alpha / m) * a.weight z := by
    cases z <;> simp [Law.mean,mul_ite,coin,weight]
  have hm : a.coin.mean a.weight = 1 :=
    (Law.marginal_mean (fun _ : U => a.coin) i a.weight).symm.trans (a.moment i)
  simp only [e,Law.mean_scale,hm,mul_one]

theorem shortage (k : Law U) (B : ℝ) (hb : 0 ≤ B) :
    (a.book U).mean (fun h => (1 - k.mean (fun i =>
      if k.p i ≤ B then a.weight (h i) else 0))^2) ≤
      k.mean (fun i => Typical.miss (k.p i ≤ B)) + B / a.alpha := by
  let w := fun i => if k.p i ≤ B then k.p i else 0
  let L := ∑ i, w i
  have wn (i) : 0 ≤ w i := by unfold w; split <;> simp [k.nonneg]
  have wb (i) : w i ≤ B := by unfold w; split <;> assumption
  have lo : 0 ≤ L := sum_nonneg fun i _ => wn i
  have hi : L ≤ 1 := by
    refine (sum_le_sum (s := univ) (g := k.p) ?_).trans_eq k.total
    intro i _; unfold w; split <;> simp [k.nonneg]
  let r := fun h : U → Option (Fin m) => ∑ i, w i * a.weight (h i)
  have e (h) : k.mean (fun i => if k.p i ≤ B then a.weight (h i) else 0) = r h := by
    simp [r,w,Law.mean,ite_mul,mul_ite]
  have avg : (a.book U).mean r = L := by
    simp only [r,Law.mean_sum,Law.mean_scale,moment,mul_one,L]
  have sq : (a.book U).mean (fun h => r h ^ 2) ≤ L^2 + B / a.alpha := by
    have le (i j : U) : (a.book U).mean
        (fun h => w i * a.weight (h i) * (w j * a.weight (h j))) ≤
        w i * w j + if i = j then (B / a.alpha) * w i else 0 := by
      simp_rw [show ∀ h : U → Option (Fin m), w i * a.weight (h i) * (w j * a.weight (h j)) =
        (w i * w j) * (a.weight (h i) * a.weight (h j)) from fun _ => by ring]
      rw [Law.mean_scale,second]
      split
      · rename_i eq; subst j
        refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (wn _) (wn _)))
        have h := mul_le_mul_of_nonneg_right (wb i) (wn i)
        have p := a.pos
        field_simp; nlinarith only [h]
      · simp
    simp only [r,pow_two,sum_mul_sum,Law.mean_sum]
    have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => le i j
    simp only [sum_add_distrib,Fintype.sum_ite_eq,← mul_sum,← sum_mul] at t
    exact t.trans (add_le_add le_rfl (mul_le_of_le_one_right (div_nonneg hb a.pos.le) hi))
  have loss : k.mean (fun i => Typical.miss (k.p i ≤ B)) = 1 - L := by
    rw [eq_sub_iff_add_eq]
    unfold Law.mean L
    rw [← sum_add_distrib,← k.total]
    apply sum_congr rfl
    intro i _; by_cases h : k.p i ≤ B <;> simp [w,Typical.miss,h]
  simp only [e,loss,sub_sq,one_pow,mul_one,Law.mean_add,Law.mean_sub,Law.mean_const,
    Law.mean_scale,avg]
  nlinarith only [sq,lo,hi]

end Param
end HB.Hash
