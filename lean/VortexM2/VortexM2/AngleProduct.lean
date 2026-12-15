import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.ZetaValues

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

def atom (z : ℂ) (j : ℕ) : ℂ := -(z^2/((j:ℂ)+1)^2)
def lump (n : ℕ) (z : ℂ) (j : ℕ) := (Complex.logTaylor (n+1) (atom z j)).re

def zetaTerm (k : ℕ) : ℝ :=
  (-1:ℝ)^(k+1)*2^(2*k-1)*Real.pi^(2*k)*bernoulli (2*k)/(2*k).factorial

theorem zeta_shift (hk : k ≠ 0) :
    HasSum (fun j : ℕ => 1 / ((j:ℝ)+1)^(2*k)) (zetaTerm k) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat hk)
  simpa [zetaTerm,hk] using h

theorem square_sum :
    HasSum (fun j : ℕ => 1 / ((j:ℝ)+1)^2) (Real.pi^2/6) := by
  simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two

theorem atom_norm (z : ℂ) (j : ℕ) : ‖atom z j‖ = ‖z‖^2 * (1 / ((j:ℝ)+1)^2) := by
  rw [atom,norm_neg,norm_div,norm_pow,norm_pow,← Complex.ofReal_natCast,
    ← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),mul_one_div]

theorem small_atom (hz : ‖z‖^2 ≤ 1/3) (j : ℕ) : ‖atom z j‖ ≤ 1/3 := by
  rw [atom_norm,mul_one_div,div_le_iff₀ (by positivity)]
  nlinarith [show 0 ≤ (j:ℝ) by positivity]

theorem atom_ne (hz : ‖z‖^2 ≤ 1/3) (j : ℕ) : 1 + atom z j ≠ 0 := by
  intro he
  have h := small_atom hz j
  rw [eq_neg_of_add_eq_zero_right he,norm_neg,norm_one] at h
  norm_num at h

theorem logProduct (hz : ‖z‖^2 ≤ 1/3) (h0 : z ≠ 0) (hs : Complex.sin (Real.pi*z) ≠ 0) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, Real.log ‖1 + atom z j‖)
    atTop (𝓝 (Real.log ‖Complex.sin (Real.pi*z)‖ - Real.log ‖(Real.pi:ℂ)*z‖)) := by
  have h := ((Real.continuousAt_log (norm_ne_zero_iff.mpr hs)).tendsto.comp
    (Complex.tendsto_euler_sin_prod z).norm).sub_const (Real.log ‖(Real.pi:ℂ)*z‖)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have ha : (Real.pi:ℂ)*z ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) h0
  have hp (j : ℕ) (_ : j ∈ Finset.range n) : ‖1 + atom z j‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (atom_ne hz j)
  change Real.log ‖(Real.pi:ℂ)*z*∏ j ∈ Finset.range n, (1 + atom z j)‖ -
    Real.log ‖(Real.pi:ℂ)*z‖ = _
  rw [norm_mul,norm_prod,Real.log_mul (norm_ne_zero_iff.mpr ha) (Finset.prod_ne_zero_iff.mpr hp),
    Real.log_prod _ _ hp]
  ring
