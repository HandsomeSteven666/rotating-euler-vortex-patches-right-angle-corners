import VortexM2.BoundaryLogEnds

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

theorem middle_bound (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi)
    (hs : s ∈ Icc (low d) (high d)) :
    |shortDensity m F d s| ≤ 24576/d := by
  have ht := trim hd
  have hp := (ht.first.trans ht.apart).trans_le hs.1
  have hq := hs.2.trans (min_le_left (d+pad d) Real.pi)
  have ha := pad_half hd.1
  have hb : d/2 ≤ s := (show d/2 ≤ low d by unfold low;linarith only [ha]).trans hs.1
  refine (short_bound hm hf hd ⟨hp,hs.2.trans (ht.inside.trans ht.phase)⟩
    (by linarith only [hq,ha,hd.1])).trans ?_
  have h : Real.log (2*d/s) ≤ 3 := by
    have hd' := hd.1
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans
      (by have hx : 2*d/s ≤ 4 := (div_le_iff₀ hp).mpr (by linarith only [hb])
          linarith only [hx])
  have hd' := hd.1
  rw [major,add_sub_assoc,← Real.log_div (by positivity : 2*d ≠ 0) hp.ne']
  exact (mul_le_mul_of_nonneg_left (by linarith only [h] : 1+Real.log (2*d/s) ≤ 4)
    (by positivity : (0:ℝ) ≤ 6144/d)).trans_eq (by ring)

theorem diagonal (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi) :
    |∫ s in low d..high d, shortDensity m F d s| ≤ 49152/2^80 := by
  have ht := trim hd
  have hp := (ht.first.trans ht.apart).le
  have hl := ht.left.le.trans ht.right
  have hi := short_i hm.1 hf hd hp hl ht.inside
  refine (intervalIntegral.abs_integral_le_integral_abs hl).trans ?_
  refine (intervalIntegral.integral_mono_on hl hi.abs
    (continuous_const.intervalIntegrable _ _) (fun _ hs => middle_bound hm hf hd hs)).trans ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  have hd' := hd.1
  have hh : high d-low d ≤ 2*pad d := by
    rw [low]
    linarith only [show high d ≤ d+pad d from min_le_left _ _]
  refine (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 24576/d)).trans ?_
  rw [pad]
  exact le_of_eq (by field_simp;ring)

end
end VortexM2.BoundaryLog
