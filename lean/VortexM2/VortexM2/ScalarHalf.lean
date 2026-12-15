import VortexM2.ScalarTrack

open Set MeasureTheory Filter
namespace VortexM2.Scalar
open FiniteCert HatMesh
noncomputable section
variable {g : HatMesh} {k : ℕ} {s u x y : ℝ} {d : Data} {w : Array ℤ}

/-- Pair a scalar density with the normalized (bounded) perturbation. -/
def pair (K : ℝ → ℝ) (f : WeightedBanach) :=
  ∫ s, K s * f.1 (clampPhase s) ∂phaseMeasure

variable {a b : ℝ} {K L : ℝ → ℝ}

theorem pair_int (h : Integrable K phaseMeasure) (f : WeightedBanach) :
    Integrable (fun s => K s * f.1 (clampPhase s)) phaseMeasure := by
  have hf := (f.1.continuous.comp clampPhase_continuous).aestronglyMeasurable (μ := phaseMeasure)
  refine (h.norm.mul_const ‖f‖).mono' (h.aestronglyMeasurable.mul hf) ?_
  filter_upwards with s
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f.1 _) (norm_nonneg _)

theorem pairing (h : Integrable K phaseMeasure) (f : WeightedBanach) :
    |pair K f| ≤ (∫ s, |K s| ∂phaseMeasure)*‖f‖ := by
  unfold pair
  rw [← Real.norm_eq_abs,← integral_mul_const]
  apply norm_integral_le_of_norm_le (h.abs.mul_const ‖f‖)
  filter_upwards with s
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f.1 _) (abs_nonneg _)

def wing (a b : ℝ) := (track a b).indicator fun s => |jac s/(b-a)| *(2*posn a b s)

theorem wing_int (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hne : a ≠ b) : Integrable (wing a b) phaseMeasure := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (track_meas a b)
    (track_deriv a b) (track_inj hne) (fun t => 2*t)
  rw [track_image ha hb hne] at h
  have hi : IntegrableOn (fun t => 2*t) (Ioo (0:ℝ) 1) :=
    ((continuous_const.mul continuous_id').integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have he : track a b ∩ Ioc 0 Real.pi = track a b :=
    inter_eq_left.mpr fun _ hs => ⟨hs.1.1,hs.1.2.le⟩
  rw [wing,integrable_indicator_iff (track_meas a b),IntegrableOn,phaseMeasure,
    Measure.restrict_restrict (track_meas a b),he]
  exact h.mp hi

theorem wing_pair (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hne : a ≠ b) (f : WeightedBanach) :
    (∫ t in (0:ℝ)..1, 2*t * f.1 (phaseOf (path a b t))) = pair (wing a b) f := by
  have h := integral_image_eq_integral_abs_deriv_smul (track_meas a b)
    (track_deriv a b) (track_inj hne) (fun t => 2*t * f.1 (phaseOf (path a b t)))
  rw [track_image ha hb hne] at h
  have he : track a b ∩ Ioc 0 Real.pi = track a b :=
    inter_eq_left.mpr fun _ hs => ⟨hs.1.1,hs.1.2.le⟩
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,h,pair,wing]
  simp_rw [← indicator_mul_left (track a b) _ (fun s => f.1 (clampPhase s))]
  rw [integral_indicator (track_meas a b),phaseMeasure,Measure.restrict_restrict (track_meas a b),he]
  apply setIntegral_congr_fun (track_meas a b)
  intro s hs
  dsimp only
  rw [path_posn hne,recover (Ioo_subset_Icc_self hs.1),smul_eq_mul,← mul_assoc |jac s/(b-a)|]

end
end VortexM2.Scalar
