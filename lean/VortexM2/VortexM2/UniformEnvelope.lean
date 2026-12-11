import VortexM2.SourceOperatorEndpoint
open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

noncomputable def absoluteLogEnvelope : ℝ := ∫ s in (-3*Real.pi)..(3*Real.pi), |Real.log s|

theorem absolute_log_shift_uniform {c : ℝ} (hc : |c|≤2*Real.pi) :
    (∫ s in (0:ℝ)..Real.pi, |Real.log (s-c)|)≤absoluteLogEnvelope := by
  have hcc := abs_le.mp hc
  unfold absoluteLogEnvelope
  rw [intervalIntegral.integral_comp_sub_right (a:=(0:ℝ)) (b:=Real.pi) (fun s => |Real.log s|) c]
  apply intervalIntegral.integral_mono_interval
  · linarith [hcc.2,Real.pi_pos]
  · linarith [Real.pi_pos]
  · linarith [hcc.1]
  · exact Eventually.of_forall (fun s => abs_nonneg _)
  · exact intervalIntegral.intervalIntegrable_log'.abs

noncomputable def uniformWEnvelope (Y : ℝ) : ℝ :=
  Real.pi*(2*Y+4*radialLogCap (2*Y))+10*absoluteLogEnvelope

theorem kernelWEnvelope_integral_uniform {d t Y : ℝ} (hd : d∈Icc 0 Real.pi)
    (ht : 0≤t) (htY : t≤Y) :
    (∫ s in (0:ℝ)..Real.pi, kernelWEnvelope d t Y s)≤uniformWEnvelope Y := by
  let F := fun c s : ℝ => |Real.log (s-c)|
  have hF (c : ℝ) : IntervalIntegrable (F c) volume 0 Real.pi := (log_shift_intervalIntegrable c 0 Real.pi).abs
  have hi (r : ℝ) : IntervalIntegrable (fun _ : ℝ => r) volume 0 Real.pi := continuous_const.intervalIntegrable _ _
  let C := 2*t+4*radialLogCap (t+Y)
  have heq : kernelWEnvelope d t Y = fun s => C+4*F 0 s+2*F d s+2*F (-d) s+2*F (2*Real.pi-d) s := by
    funext s
    simp [kernelWEnvelope,F,C]
  rw [heq]
  rw [intervalIntegral.integral_add (((hi C).add ((hF 0).const_mul 4)).add ((hF d).const_mul 2)|>.add ((hF (-d)).const_mul 2)) ((hF (2*Real.pi-d)).const_mul 2),
    intervalIntegral.integral_add (((hi C).add ((hF 0).const_mul 4)).add ((hF d).const_mul 2)) ((hF (-d)).const_mul 2),
    intervalIntegral.integral_add ((hi C).add ((hF 0).const_mul 4)) ((hF d).const_mul 2),
    intervalIntegral.integral_add (hi C) ((hF 0).const_mul 4)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul]
  have hb (c : ℝ) (hc : |c|≤2*Real.pi) : (∫ s in (0:ℝ)..Real.pi, F c s) ≤ absoluteLogEnvelope :=
    absolute_log_shift_uniform hc
  have hzero := hb 0 (by simp [Real.pi_pos.le])
  have hleft := hb d (by rw [abs_of_nonneg hd.1]; linarith [hd.2,Real.pi_pos])
  have hmid := hb (-d) (by rw [abs_neg,abs_of_nonneg hd.1]; linarith [hd.2,Real.pi_pos])
  have hright := hb (2*Real.pi-d) (by rw [abs_of_nonneg (by linarith [hd.2,Real.pi_pos])]; linarith [hd.1])
  have hcy : Real.cosh (t+Y)≤Real.cosh (2*Y) :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (by linarith : 0≤t+Y),abs_of_nonneg (by linarith : 0≤2*Y)]; linarith)
  have hcy' := Real.log_le_log (show 0<Real.cosh (t+Y)+1 by positivity)
    (add_le_add_right hcy 1)
  have hrad : radialLogCap (t+Y)≤radialLogCap (2*Y) := by unfold radialLogCap; linarith
  have hc : C≤2*Y+4*radialLogCap (2*Y) := by dsimp only [C]; linarith
  unfold uniformWEnvelope
  linarith [mul_le_mul_of_nonneg_left hc Real.pi_pos.le]

#print axioms absolute_log_shift_uniform
#print axioms kernelWEnvelope_integral_uniform
end VortexM2
