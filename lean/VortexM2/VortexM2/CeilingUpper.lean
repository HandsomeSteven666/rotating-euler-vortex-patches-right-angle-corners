import VortexM2.CeilingHeightIntegral
import VortexM2.CeilingCost

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

theorem full_int (hd : d ∈ Ioc 0 Real.pi) : Integrable (Corner.J d) phaseMeasure := by
  have hm := (clampedCandidate_continuous oldCoefficients).measurable
  have hi := weightedBoundary_intervalIntegrable hm
    (show d ∈ Icc 0 Real.pi from ⟨hd.1.le,hd.2⟩)
    (Corner.size hd).1 (fun _ h => (Corner.size h).1) (fun _ h => (Corner.size h).2.2)
  unfold Corner.J
  simp_rw [weight_two]
  exact hi.1

theorem old_bounds (hd : d ∈ Ioc 0 Real.pi) : old d ∈ Ioc 0 (2*d) ∧ old d ≤ 16/5 :=
  ⟨⟨(lt_min hd.1 (half_pos Real.pi_pos)).trans_le (minimum hd),
    (Corner.size hd).2.1⟩,(Corner.size hd).2.2⟩

theorem split_kernel (d s : ℝ) :
    Corner.J d s = vert (old d) s +
      weight 2 (old s)*turn (old d-old s) d s := by
  unfold Corner.J vert turn kernelW kernelDminus kernelDplus kernelN
  ring

theorem total_upper (hd : d ∈ Ioc 0 Real.pi) :
    (∫ s, Corner.J d s ∂phaseMeasure) ≤ 5*(d*endpointWeight d) := by
  obtain ⟨i,hi⟩ := lid_cost hd
  obtain ⟨j,hj⟩ := turn_cost hd
  have he := integral_mono_ae (full_int hd) (i.add'' j) (by
    filter_upwards [regular_ae d] with s hs
    obtain ⟨ht,hu⟩ := old_bounds hd
    rw [split_kernel]
    exact add_le_add (vert_lid hs.1 ⟨ht.1,hu⟩) (major_angle hd hs _))
  rw [integral_add i j] at he
  linarith only [he,hi,hj]

theorem scale_pos (hd : d ∈ Ioc 0 Real.pi) : 0 < d*endpointWeight d :=
  mul_pos hd.1 (add_pos_of_pos_of_nonneg one_pos
    (Real.log_nonneg ((one_le_div hd.1).mpr hd.2)))

theorem upper (hd : d ∈ Ioc 0 Real.pi) :
    boundaryMultiplier old d (old d)/(d*endpointWeight d) ≤ 2/5 := by
  rw [boundary_two,boundary]
  change 1/(4*Real.pi)*(∫ s, Corner.J d s ∂phaseMeasure)/(d*endpointWeight d) ≤ _
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (scale_pos hd),div_le_iff₀ (by positivity)]
  linarith only [total_upper hd,
    mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (scale_pos hd).le,scale_pos hd]

#print axioms upper

end
end VortexM2.Ceiling
