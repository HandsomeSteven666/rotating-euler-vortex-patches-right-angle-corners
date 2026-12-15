import VortexM2.AtlasLayer

open Set MeasureTheory Filter
namespace VortexM2.Moments
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
open FarQuad (rule error circle)
variable {A H : Poly} {G : ℝ → ℝ} {M c h ξ ε : ℝ} {X Z T : ℂ} {n i j : ℕ}

structure Panel (a h : ℝ) : Prop where
  pos : 0 < a
  high : a+h ≤ Real.pi
  step : 0 < h
  short : h ≤ 1/32
  width : 10*h ≤ a
  narrow : a+h ≤ 1/8 ∨ 80*h ≤ a

def mid (a h : ℝ) := a+h/2
def arg (a h t : ℝ) := h*t+(a-h)
def line (a h : ℝ) (T : ℂ) := h*T + Complex.ofReal (a-h)

theorem Panel.center (p : Panel a h) : mid a h ∈ Ioc 0 Real.pi := by
  unfold mid
  constructor <;> linarith only [p.pos,p.step,p.high]

theorem Panel.real (p : Panel a h) (ht : t ∈ Icc (1:ℝ) 2) :
    arg a h t ∈ Ioc 0 Real.pi := by
  rw [arg]
  constructor <;> linarith only [p.pos,p.high,
    mul_le_mul_of_nonneg_left ht.1 p.step.le,mul_le_mul_of_nonneg_left ht.2 p.step.le]

theorem line_real (a h t : ℝ) : line a h t = (arg a h t:ℂ) := by simp [line,arg]

theorem Panel.region (p : Panel a h) (ht : circle T) :
    Atlas.Region (mid a h) (line a h T) := by
  have hd : ‖line a h T-mid a h‖ ≤ h*(5/8) := by
    rw [show line a h T-mid a h = (h:ℂ)*(T-3/2) by unfold line mid;push_cast;ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.step]
    exact mul_le_mul_of_nonneg_left ht p.step.le
  rw [mid] at hd
  refine ⟨p.center,?_,?_⟩
  · rw [mid]
    linarith only [hd,p.width,p.step]
  rw [mid]
  rcases p.narrow with h1|h1
  · exact Or.inl (by linarith only [h1,p.step])
  exact Or.inr (by linarith only [h1,p.step,hd])

end
end VortexM2.Moments
