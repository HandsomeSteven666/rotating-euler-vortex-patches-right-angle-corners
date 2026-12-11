import VortexM2.InnerDerivative

open MeasureTheory Set Filter
namespace VortexM2

noncomputable def radialLogCap (M : ℝ) : ℝ :=
  Real.log (Real.cosh M + 1) + |Real.log (2/Real.pi^2)|

noncomputable def kernelWEnvelope (d T Y s : ℝ) : ℝ :=
  2*T + 4*radialLogCap (T+Y) + 4*|Real.log s| + 2*|Real.log (s-d)| +
    2*|Real.log (s+d)| + 2*|Real.log (s-(2*Real.pi-d))|

theorem kernelWEnvelope_intervalIntegrable (d T Y : ℝ) :
    IntervalIntegrable (kernelWEnvelope d T Y) volume 0 Real.pi := by
  have h (q : ℝ) : IntervalIntegrable (fun s => |Real.log (s-q)|) volume 0 Real.pi :=
    (log_shift_intervalIntegrable q 0 Real.pi).abs
  have h0 : IntervalIntegrable (fun s => |Real.log s|) volume 0 Real.pi := by
    simpa only [sub_zero] using h 0
  have hplus : IntervalIntegrable (fun s => |Real.log (s+d)|) volume 0 Real.pi := by
    simpa only [sub_neg_eq_add] using h (-d)
  unfold kernelWEnvelope
  exact ((((continuous_const.intervalIntegrable _ _).add
      (h0.const_mul 4)).add ((h d).const_mul 2)).add (hplus.const_mul 2)).add
     ((h (2*Real.pi-d)).const_mul 2)

theorem kernelWEnvelope_nonneg (d T Y s : ℝ) (hT : 0 ≤ T) : 0 ≤ kernelWEnvelope d T Y s := by
  unfold kernelWEnvelope radialLogCap
  have h := Real.log_nonneg (show 1 ≤ Real.cosh (T+Y)+1 by linarith [Real.one_le_cosh (T+Y)])
  linarith [abs_nonneg (Real.log (2/Real.pi^2)), abs_nonneg (Real.log s),
    abs_nonneg (Real.log (s-d)), abs_nonneg (Real.log (s+d)),
    abs_nonneg (Real.log (s-(2*Real.pi-d)))]

theorem kernelW_abs_le_envelope {d t s y T Y : ℝ}
    (hd : d ∈ Icc (0:ℝ) Real.pi) (hs : s ∈ Ioc (0:ℝ) Real.pi)
    (hmiss : s ≠ d) (hmiss2 : s ≠ (2*Real.pi-d))
    (hT : 0 ≤ T) (ht : |t| ≤ T) (hy : 0 ≤ y) (hY : y ≤ Y) :
    |kernelW d t s y| ≤ kernelWEnvelope d T Y s := by
  have hcap : 0 ≤ T+Y := by linarith
  have hdy : |t-y| ≤ T+Y := by rw [abs_le] at ht ⊢; constructor <;> linarith
  have h0 := log_kernelN_abs_bound (y := y) (ne_of_gt hs.1) (by simpa [abs_of_pos hs.1] using hs.2)
    hcap (by simpa only [abs_of_nonneg hy] using show y ≤ T+Y by linarith)
  have h1 := log_kernelN_abs_bound (sub_ne_zero.mpr hmiss)
    (show |s-d| ≤ Real.pi by rw [abs_le]; exact ⟨by linarith [hs.1, hd.2], by linarith [hs.2, hd.1]⟩)
    hcap hdy
  have h2 : |Real.log (kernelDplus d t s y)| ≤
      radialLogCap (T+Y) + 2*|Real.log (s+d)| + 2*|Real.log (s-(2*Real.pi-d))| := by
    by_cases hx : s+d ≤ Real.pi
    · have ha := log_kernelN_abs_bound (show s+d ≠ 0 by linarith [hs.1, hd.1])
        (show |s+d| ≤ Real.pi by rw [abs_of_pos (by linarith [hs.1, hd.1])]; exact hx)
        hcap hdy
      change |Real.log (kernelN (s+d) (t-y))| ≤ _
      unfold radialLogCap
      linarith [abs_nonneg (Real.log (s-(2*Real.pi-d)))]
    · have hhx : Real.pi < s+d := lt_of_not_ge hx
      have ha := log_kernelN_abs_bound (sub_ne_zero.mpr hmiss2)
        (show |s-(2*Real.pi-d)| ≤ Real.pi by
          rw [abs_le]
          exact ⟨by linarith, by linarith [hs.2, hd.2, Real.pi_pos]⟩)
        hcap hdy
      have he : kernelN (s-(2*Real.pi-d)) (t-y) = kernelDplus d t s y := by
        rw [show s-(2*Real.pi-d) = (s+d)-2*Real.pi by ring]
        simp only [kernelN, kernelDplus, Real.cos_sub_two_pi]
      rw [he] at ha
      unfold radialLogCap
      linarith [abs_nonneg (Real.log (s+d))]
  have ht2 : |2*t| ≤ 2*T := by
    rw [abs_mul, abs_of_pos (by norm_num : 0<(2:ℝ))]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  have htri := (abs_sub (2*t+2*Real.log (kernelN s y) - Real.log (kernelDminus d t s y))
    (Real.log (kernelDplus d t s y))).trans (add_le_add_right
      (abs_sub (2*t+2*Real.log (kernelN s y)) (Real.log (kernelDminus d t s y))) _)
  have hp := abs_add_le (2*t) (2*Real.log (kernelN s y))
  simp only [abs_mul, abs_of_pos (by norm_num : 0<(2:ℝ))] at hp
  change |kernelW d t s y| ≤ _
  unfold kernelWEnvelope radialLogCap at *
  change |Real.log (kernelDminus d t s y)| ≤ _ at h1
  unfold kernelW
  linarith

end VortexM2
#print axioms VortexM2.kernelW_abs_le_envelope
