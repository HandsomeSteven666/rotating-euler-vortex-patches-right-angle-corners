import VortexM2.BoundaryLogShared

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

def unitStep (g : ℝ) (u : ℂ) := (1-u)/(g:ℂ)

def pole (g : ℝ) (c : ℂ) (r : ℝ) := (g:ℂ)*c/((r:ℂ)-c)

def mode (g : ℝ) (c : ℂ) (r : ℝ) (j : ℕ) := c^2 * pole g c r ^j

def term (g : ℝ) (u : ℂ) (j : ℕ) :=
  (-1:ℂ)^(j+1) * unitStep g u ^j / (j:ℂ)

theorem ratio_eq (hg : 0 < g) (u c : ℂ) (r : ℝ) :
    ratio u c r = unitStep g u * pole g c r := by
  have hp : (g:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [ratio,unitStep,pole,← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ hp]

theorem pole_eq (g : ℝ) (hc : (r:ℂ)-c ≠ 0) :
    ((r:ℂ)-c)*pole g c r = (g:ℂ)*c := by rw [pole,mul_div_cancel₀ _ hc]

theorem shift_modes (g : ℝ) (u : ℂ) (hc : (r:ℂ)-c ≠ 0) (j : ℕ) :
    ((r:ℂ)^2-(u*c)^2)*pole g c r^(j+2) =
    (g:ℂ)^2*mode g c r j + 2*g*mode g c r (j+1) + (1-u^2)*mode g c r (j+2) := by
  have h := pole_eq g hc
  have he : (r:ℂ)*pole g c r = (g:ℂ)*c+c*pole g c r := by
    rw [sub_mul,sub_eq_iff_eq_add] at h
    exact h
  unfold mode
  rw [pow_add,pow_succ]
  linear_combination pole g c r^j*((r:ℂ)*pole g c r+((g:ℂ)*c+c*pole g c r))*he

theorem series_zero (hg : 0 < g) (u c : ℂ) (r : ℝ) :
    series 0 u c r = ((1-u^2)*unitStep g u)*mode g c r 1 := by
  have he (x : ℂ) : Complex.logTaylor 2 x = x := by
    norm_num [Complex.logTaylor,Finset.sum_range_succ]
  simp only [series,zero_add,he,sub_self,mul_zero,zero_add,mode,pow_one,ratio_eq hg]
  ring

end
end VortexM2.BoundaryLog
