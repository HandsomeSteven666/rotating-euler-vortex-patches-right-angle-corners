import VortexM2.RimKernel

open Set MeasureTheory Filter
namespace VortexM2.Rim
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (logs)

theorem Q_eq (a b y s : ℝ) : 2 * Q a b y s =
    kernelW Real.pi roof s y - (kernelW a low s y + kernelW b high s y) := by
  rw [top_eq,Q,Five.logs,Five.logs]
  unfold kernelW kernelDminus kernelDplus kernelN low high roof
  ring

theorem formula (a b r : ℝ) (hy : RegularY y) :
    (∫ s in r..Real.pi, Q a b y s) = Fourth.balance a b y r := by
  have i := (kernelW_angle_continuous Real.pi roof y hy.1 hy.2.1.ne').intervalIntegrable
    (μ := volume) r Real.pi
  have j := (kernelW_angle_continuous a low y hy.1 hy.2.2.1).intervalIntegrable
    (μ := volume) r Real.pi
  have k := (kernelW_angle_continuous b high y hy.1 hy.2.2.2).intervalIntegrable
    (μ := volume) r Real.pi
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [Q_eq]
  rw [intervalIntegral.integral_sub i (j.add k),intervalIntegral.integral_add j k]
  change Band.tail r roof y Real.pi - (Band.tail r low y a + Band.tail r high y b) = _
  rw [suffix_integral _ _ hy.1 hy.2.1.ne',suffix_integral _ _ hy.1 hy.2.2.1,
    suffix_integral _ _ hy.1 hy.2.2.2,min_eq_right hy.2.1.le,Fourth.balance]
  ring

theorem total (a b : ℝ) (hy : RegularY y) (hl : y < low) :
    (∫ s in (0:ℝ)..Real.pi, Q a b y s) = -2*Real.pi*y := by
  have h0 (d v : ℝ) : Five.corr d 0 v = 0 := by simp [Five.corr,Five.freq]
  have hv : y ≤ high := hl.le.trans (by norm_num [low,high])
  rw [formula a b 0 hy,Fourth.balance,min_eq_right hl.le,min_eq_right hv,h0,h0,h0,h0]
  ring

theorem suffix_bound (a b : ℝ) (hy : RegularY y) (hr : r ≤ Real.pi)
    (h : ∀ s ∈ Icc r Real.pi, Q a b y s ≤ c) :
    Fourth.balance a b y r ≤ (Real.pi-r)*c := by
  have he := intervalIntegral.integral_mono_on hr ((ct a b hy).intervalIntegrable (μ := volume) _ _)
    ((continuous_const (y := c)).intervalIntegrable _ _) h
  rwa [formula _ _ _ hy,intervalIntegral.integral_const,smul_eq_mul] at he

end
end VortexM2.Rim
