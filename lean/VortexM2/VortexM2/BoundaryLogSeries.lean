import VortexM2.BoundaryLogDilation

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

variable {u : ℂ}

def series (n : ℕ) (u c : ℂ) (r : ℝ) :=
  let q := ratio u c r
  ((r:ℂ)^2-(u*c)^2)*(Complex.logTaylor (n+2) q-q) + (1-u^2)*c^2*q

theorem factor_ratio (h : Small u c r) :
    ((r:ℂ)-c)*ratio u c r = (1-u)*c := by
  rw [ratio,mul_div_cancel₀ _ h.ne]

theorem remove (h : Small u c r) (n : ℕ) :
    piece u c r - series n u c r =
      ((r:ℂ)^2-(u*c)^2)*(Complex.log (1+ratio u c r)-Complex.logTaylor (n+2) (ratio u c r)) := by
  rw [piece,h.phase]
  unfold series
  dsimp only
  linear_combination ((r:ℂ)+c)*factor_ratio h

theorem log_error (h : ‖z‖ ≤ 1/4) (n : ℕ) :
    ‖Complex.log (1+z)-Complex.logTaylor (n+2) z‖ ≤ ‖z‖^2*(1/4:ℝ)^n := by
  have ha : 1/2 ≤ 1-‖z‖ := by linarith only [h]
  have hb := one_div_le_one_div_of_le (by norm_num) ha
  rw [one_div] at hb
  norm_num at hb
  refine (Complex.norm_log_sub_logTaylor_le (n+1) (z:=z) (by linarith only [h])).trans ?_
  rw [div_le_iff₀ (by positivity),show n+1+1 = 2+n by omega,pow_add]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) h n) (sq_nonneg _))
    (by push_cast;linarith only [hb,Nat.cast_nonneg (α:=ℝ) n]) (by positivity) (by positivity)

end
end VortexM2.BoundaryLog
