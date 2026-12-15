import VortexM2.ProbeColumn

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem margin (hd : d ∈ Icc 0 Arch.mid) :
    7/4*Real.cos d+d ≤ Real.pi-1 := by
  have hu : d/2 ≤ 4/5 := by
    have hh := hd.2
    unfold Arch.mid at hh
    linarith [Real.pi_lt_d2]
  have hp := div_nonneg hd.1 two_pos.le
  have hx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hu 2) hd.1
  have hl : 7/16*d ≤ Real.sin (d/2) := by
    linarith only [sin_cubic_lower hp,hd.1,hx]
  have h := Ceiling.gap_eq d
  unfold Ceiling.gap at h
  have hc : 3/8*d^2 ≤ 1-Real.cos d := by
    linarith only [h,sq_nonneg d,pow_le_pow_left₀
      (mul_nonneg (by norm_num) hd.1) hl 2]
  linarith only [Real.pi_gt_d2,hc,sq_nonneg (d-16/21)]

def right (d s : ℝ) :=
  2*((1+Real.cos s)*(-6/5) + (-(Real.cos d*Real.cos s))*(21/10))

def envelope (d s : ℝ) :=
  if s ≤ d then 0 else if s ≤ Arch.mid then -12/5 else right d s

theorem right_int (d : ℝ) :
    IntervalIntegrable (right d) volume Arch.mid Real.pi ∧
    (∫ s in Arch.mid..Real.pi, right d s) = -12/5*(Real.pi/2-1)+21/5*Real.cos d := by
  have h : Continuous (right d) := by unfold right; fun_prop
  have i := h.intervalIntegrable (μ := volume) Arch.mid Real.pi
  have hd (x : ℝ) : HasDerivAt
      (fun z => 2*((z+Real.sin z)*(-6/5)+(-(Real.cos d*Real.sin z))*(21/10)))
      (right d x) x := by
    convert (((((hasDerivAt_id' x).add (Real.hasDerivAt_sin x)).mul_const (-6/5)).add
      ((((Real.hasDerivAt_sin x).const_mul (Real.cos d)).neg).mul_const (21/10))).const_mul 2)
      using 1
  refine ⟨i,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) i,
    Arch.mid,Real.sin_pi,Real.sin_pi_div_two]
  ring

theorem angular (hd : d ∈ Icc 0 Arch.mid) : Integrable (envelope d) phaseMeasure ∧
    (∫ s, envelope d s ∂phaseMeasure) ≤ 0 := by
  have h0 : IntervalIntegrable (fun _ => (0:ℝ)) volume 0 d := continuous_const.intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun _ => (-12/5:ℝ)) volume d Arch.mid :=
    continuous_const.intervalIntegrable _ _
  obtain ⟨i,hi⟩ := Sharp.replace hd.1 h0 (g := envelope d) (fun _ hx => if_pos hx.2)
  obtain ⟨j,hj⟩ := Sharp.replace hd.2 h1 (g := envelope d)
    (fun _ hx => by rw [envelope,if_neg hx.1.not_le,if_pos hx.2])
  obtain ⟨k,hk⟩ := Sharp.replace Arch.mid_mem.2 (right_int d).1 (g := envelope d)
    (fun _ hx => by rw [envelope,if_neg (hd.2.trans_lt hx.1).not_le,if_neg hx.1.not_le])
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp ((i.trans j).trans k),?_⟩
  rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals (i.trans j) k,
    ← intervalIntegral.integral_add_adjacent_intervals i j,hi,hj,hk,
    intervalIntegral.integral_zero,intervalIntegral.integral_const,smul_eq_mul,(right_int d).2,
    Arch.mid]
  linarith only [margin hd]

end
end VortexM2.Probe
