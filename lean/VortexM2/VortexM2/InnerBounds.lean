import VortexM2.KernelEnvelope

open MeasureTheory Set
namespace VortexM2

theorem regular_cos_angles {d s : ℝ} (hd : d ∈ Icc (0:ℝ) Real.pi) (hs : s ∈ Ioc (0:ℝ) Real.pi)
    (hm : s ≠ d) (hp : s ≠ 2*Real.pi-d) :
    Real.cos s < 1 ∧ Real.cos (s-d) < 1 ∧ Real.cos (s+d) < 1 := by
  have h (x : ℝ) (hl : -(2*Real.pi) < x) (hr : x < 2*Real.pi) (hn : x ≠ 0) : Real.cos x < 1 :=
    lt_of_le_of_ne (Real.cos_le_one x)
      (fun hq => hn ((Real.cos_eq_one_iff_of_lt_of_lt hl hr).mp hq))
  refine ⟨h s (by linarith [hs.1, Real.pi_pos]) (by linarith [hs.2, Real.pi_pos]) hs.1.ne', ?_, ?_⟩
  · exact h (s-d) (by linarith [hs.1,hd.2,Real.pi_pos]) (by linarith [hs.2,hd.1,Real.pi_pos])
      (sub_ne_zero.mpr hm)
  · have hg : s+d < 2*Real.pi := lt_of_le_of_ne (by linarith [hs.2,hd.2])
      (fun hq => hp (by linarith))
    exact h (s+d) (by linarith [hs.1,hd.1,Real.pi_pos]) hg (ne_of_gt (by linarith [hs.1,hd.1]))

theorem exp_neg_abs_le_cap {t T : ℝ} (h : |t| ≤ T) :
    |correctionH t| ≤ 1 + Real.exp T := by
  have ht : -t ≤ T := (neg_le_abs t).trans h
  have hE := Real.exp_le_exp.mpr ht
  unfold correctionH
  exact (abs_sub (1:ℝ) (Real.exp (-t))).trans (by simpa [abs_of_pos (Real.exp_pos (-t))] using hE)

theorem innerResidual_abs_envelope {d s b t T Y : ℝ}
    (hd : d ∈ Icc (0:ℝ) Real.pi) (hs : s ∈ Ioc (0:ℝ) Real.pi)
    (hm : s ≠ d) (hp : s ≠ 2*Real.pi-d)
    (hb : 0 ≤ b) (hbY : b ≤ Y) (hT : 0 ≤ T) (ht : |t| ≤ T) :
    |innerResidual d s b t| ≤ Y*kernelWEnvelope d T Y s +
      2*(1+Real.exp T)*(∫ y in (0:ℝ)..b, Real.exp (-y)*kernelU s y) := by
  let B := kernelWEnvelope d T Y s
  have hB : 0 ≤ B := kernelWEnvelope_nonneg d T Y s hT
  let w := fun y : ℝ => Real.exp (-y)
  let U := kernelU s
  let K := kernelCorrected d t s
  let C := 2*(1+Real.exp T)
  rcases regular_cos_angles hd hs hm hp with ⟨h0,hl,hr⟩
  have hW : Continuous (kernelW d t s) := continuous_iff_continuousAt.mpr fun y =>
    (kernelW_deriv_source d t s y (kernelN_ne_of_cos_lt h0 y)
      (kernelN_ne_of_cos_lt hl (t-y)) (kernelN_ne_of_cos_lt hr (t-y))).continuousAt
  have hU : Continuous U := continuous_const.add
    (Real.continuous_sinh.div (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt h0))
  have hK : Continuous K := hW.sub (continuous_const.mul hU)
  have hw : Continuous w := Real.continuous_exp.comp continuous_neg
  have hCU : Continuous (fun y => C*(w y*U y)) := continuous_const.mul (hw.mul hU)
  have hBd : Continuous (fun y => B+C*(w y*U y)) := continuous_const.add hCU
  have h := intervalIntegral.integral_mono_on hb
    ((hw.mul hK).abs.intervalIntegrable (μ := volume) 0 b)
    (hBd.intervalIntegrable (μ := volume) 0 b) ?_
  · have hfirst := intervalIntegral.abs_integral_le_integral_abs (f := fun y => w y*K y)
      (μ := volume) hb
    have hcalc : (∫ y in (0:ℝ)..b, B+C*(w y*U y)) =
      b*B+C*(∫ y in (0:ℝ)..b,w y*U y) := by
      rw [intervalIntegral.integral_add
        ((continuous_const : Continuous (fun _ : ℝ => B)).intervalIntegrable (μ := volume) 0 b)
        (hCU.intervalIntegrable (μ := volume) 0 b), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul]
      simp
    rw [hcalc] at h
    exact hfirst.trans (h.trans (add_le_add_right (mul_le_mul_of_nonneg_right hbY hB) _))
  · intro y hy
    have his : 0 ≤ U y := by
      unfold U kernelU
      exact add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr hy.1)
        (le_of_lt (sub_pos.mpr (h0.trans_le (Real.one_le_cosh y)))))
    have hw0 : 0 ≤ w y := (Real.exp_pos _).le
    have hw1 : w y ≤ 1 := by
      dsimp [w]
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith [hy.1])
    have hWb : |kernelW d t s y| ≤ B :=
      kernelW_abs_le_envelope hd hs hm hp hT ht hy.1 (hy.2.trans hbY)
    have hCb : 2*|correctionH t| ≤ C := mul_le_mul_of_nonneg_left (exp_neg_abs_le_cap ht) (by norm_num)
    rw [abs_mul, abs_of_nonneg hw0]
    have hKb : |K y| ≤ |kernelW d t s y| + 2*|correctionH t| * U y := by
      dsimp [K]
      unfold kernelCorrected
      apply (abs_sub _ _).trans
      simp only [abs_mul, abs_of_nonneg his, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), U]
      exact le_rfl
    apply (mul_le_mul_of_nonneg_left hKb hw0).trans
    rw [mul_add, show w y * (2*|correctionH t| * U y) = 2*|correctionH t| * (w y*U y) by ring]
    exact add_le_add ((mul_le_mul_of_nonneg_left hWb hw0).trans
      (mul_le_of_le_one_left hB hw1)) (mul_le_mul_of_nonneg_right hCb (mul_nonneg hw0 his))

end VortexM2
#print axioms VortexM2.innerResidual_abs_envelope
