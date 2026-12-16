import VortexM2.BoundaryLogBasis

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

def start (g : ℝ) (u : ℂ) := (1-u^2)*unitStep g u
def lead (g : ℝ) (u : ℂ) (j : ℕ) := term g u (j+2)*(g:ℂ)^2
def middle (g : ℝ) (u : ℂ) (j : ℕ) := term g u (j+2)*(2*g)
def last (g : ℝ) (u : ℂ) (j : ℕ) := term g u (j+2)*(1-u^2)

theorem taylor_step (hg : 0 < g) (u c : ℂ) (r : ℝ) (j : ℕ) :
    Complex.logTaylor (j+1+2) (ratio u c r) =
      Complex.logTaylor (j+2) (ratio u c r) + term g u (j+2)*pole g c r^(j+2) := by
  rw [show j+1+2 = j+2+1 by omega,Complex.logTaylor_succ,Pi.add_apply,term,ratio_eq hg,mul_pow]
  ring

theorem advance (hg : 0 < g) (hc : (r:ℂ)-c ≠ 0) (u : ℂ) (j : ℕ) :
    series (j+1) u c r = series j u c r + lead g u j*mode g c r j +
      middle g u j*mode g c r (j+1) + last g u j*mode g c r (j+2) := by
  simp only [series,taylor_step hg,lead,middle,last]
  linear_combination term g u (j+2)*shift_modes g u hc j

theorem symmetry (g : ℝ) (u : ℂ) (j : ℕ) :
    start g (conj u) = conj (start g u) ∧
    lead g (conj u) j = conj (lead g u j) ∧
    middle g (conj u) j = conj (middle g u j) ∧
    last g (conj u) j = conj (last g u j) := by
  have h : conj (2:ℂ) = 2 := by rw [← one_add_one_eq_two,map_add,map_one]
  simp [start,lead,middle,last,term,unitStep,h]

end
end VortexM2.BoundaryLog
