module
public import HB.Rounding
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace HB.Grid

structure Param where
  D : ℕ
  θ : ℝ
  B : ℝ
  T : ℝ
  pos : 0 < θ
  cost : 256*(∑ i, weight (16*θ) i) ≤ exp B
  margin : (D:ℝ)*θ^2/8*2368*2368 + (512*B+4) + θ*(2304*64 + 16*128) ≤ θ*2304*T

def tagged : Param where
  D := 1
  θ := 7/100
  B := 64/10
  T := 128/(6/5)
  pos := by norm_num
  cost := net_cost _ _ (by norm_num) (by norm_num) (by norm_num)
  margin := by norm_num

def binary : Param where
  D := 2
  θ := 1/20
  B := 66/10
  T := 128/(40/39)
  pos := by norm_num
  cost := net_cost _ _ (by norm_num) (by norm_num) (by norm_num)
  margin := by norm_num

variable {N : Type} [Fintype N]

def center (p : Param) (M : N → N → ℝ) := fun i j => p.θ * (M i j - 1/4)

def score (p : Param) (M : N → N → ℝ) (a b : N → ℝ) :=
  bil (center p M) a b - (p.D:ℝ)*p.θ^2/8 * energy a * energy b - 16*p.θ*(fee a + fee b)

theorem shape (size : Fintype.card N = 256) (x : N → ℝ) (h : unitVec x) :
    energy (fun i => 48*|x i|) = 2304 ∧
    fee (fun i => 48*|x i|) = 4608 - 6*(∑ i, 48*|x i|) ∧
    (∑ i, 48*|x i|) ≤ 768 ∧ ∀ i, 48*|x i| ≤ 48 := by
  have e : energy (fun i => 48*|x i|) = 2304 := by
    simp only [energy,mul_pow,sq_abs,← mul_sum,show (∑ i, x i^2) = 1 from h]
    norm_num
  have f : fee (fun i => 48*|x i|) = 4608 - 6*(∑ i, 48*|x i|) := by
    unfold fee
    simp_rw [show ∀ a : ℝ, (a-3)^2 = a^2+9-6*a by intro; ring]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum]
    unfold energy at e
    rw [e,sum_const,card_univ,size]
    norm_num
  refine ⟨e,f,?_,fun i => ?_⟩
  · linarith [show 0 ≤ fee (fun i => 48*|x i|) from sum_nonneg fun i _ => sq_nonneg _]
  · nlinarith [h.sq_le i,sq_abs (x i)]

theorem spectral (p : Param) (size : Fintype.card N = 256) (M : N → N → ℝ)
    (h : ∀ a b : N → Digit, score p M (val ∘ a) (val ∘ b) ≤ 512*p.B+4)
    (x y : N → ℝ) (hx : unitVec x) (hy : unitVec y) :
    bil M (fun i => |x i|) (fun i => |y i|) ≤ p.T := by
  obtain ⟨ex,fx,sx,xx⟩ := shape size _ hx
  obtain ⟨ey,fy,sy,yy⟩ := shape size _ hy
  have t := p.pos
  have z := interpolate size (center p M) (p.D*p.θ^2/8) (16*p.θ) (512*p.B+4)
    (by positivity) (by positivity) (fun a b => by have := h a b; unfold score at this; linarith only [this])
    _ _ (fun i => by positivity) (fun i => by positivity) xx yy
  rw [ex,ey,fx,fy] at z
  have e : bil (center p M) (fun i => 48*|x i|) (fun i => 48*|y i|) =
      p.θ*2304*bil M (fun i => |x i|) (fun i => |y i|) -
      p.θ/4 * ((∑ i, 48*|x i|)*(∑ i, 48*|y i|)) := by
    rw [mul_comm (∑ i, 48*|x i|)]
    simp only [bil,center,mul_sum,sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e] at z
  let u := ∑ i, 48*|x i|
  let v := ∑ i, 48*|y i|
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have t' : 0 ≤ p.θ * (768*u+768*v-2*u*v) :=
    mul_nonneg t.le (by linarith only [mul_nonneg hu (sub_nonneg.mpr sy),mul_nonneg hv (sub_nonneg.mpr sx)])
  apply le_of_mul_le_mul_left _ (show 0 < p.θ*2304 by positivity)
  unfold u v at t'
  linarith only [z,t',p.margin]

end HB.Grid
