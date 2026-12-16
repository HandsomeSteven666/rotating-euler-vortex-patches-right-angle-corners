import VortexM2.BoundaryLogEvalPair

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {J : ℂ → ℂ}

def evalDensity (J : ℂ → ℂ) (m : ℕ) (F : ℝ → ℝ) (d s : ℝ) :=
  (m:ℝ)/d^2 * ∑ k ∈ Finset.range m, evalPair J (mfoldPolarPoint m d (F d))
    (polarUnit (Orbit.angle m k s)) (rad m (F s))

theorem evalDensity_error (hj : LogApprox J) (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y)
    (hd : d ∈ Ioc 0 Real.pi) (he : 1/2^300 ≤ d/2^100) (hs : Retained d s) :
    |evalDensity J m F d s-shortDensity m F d s| ≤ 2^112 * unitError / d^2 := by
  have hh : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  have hp := hd.1
  have hu := unit_pos
  rw [evalDensity,shortDensity,← mul_sub,← Finset.sum_sub_distrib,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)/d^2)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun k _ => evalPair_error hj hm hf hd he hs k)) (by positivity)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [← mul_assoc,← sq]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2)
    (by positivity)).trans (by linarith only [hu])

def logCost : ℝ := 1/10^19

set_option exponentiation.threshold 512 in
theorem eval_cost (hd : 1/2^300 ≤ d/2^100) :
    96*d*(2^112 * unitError / d^2) ≤ logCost := by
  have hh : 1/2^200 ≤ d := by linarith only [hd]
  have hp : 0 < d := lt_of_lt_of_le (by positivity) hh
  rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hp)]
  have h : 96*(2^112*unitError) ≤ logCost*d := by
    unfold unitError logCost
    linarith only [hh]
  exact (show _ = 96*(2^112*unitError)*d by ring).trans_le
    ((mul_le_mul_of_nonneg_right h hp.le).trans_eq (by ring))

end
end VortexM2.BoundaryLog
