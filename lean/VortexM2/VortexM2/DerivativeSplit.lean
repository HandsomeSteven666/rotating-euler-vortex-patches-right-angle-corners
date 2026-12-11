import VortexM2.BoundaryBalance

open MeasureTheory Set Filter
namespace VortexM2

theorem source_tangent_intervalIntegrable {G H : ℝ → ℝ} {d t Y κ L : ℝ}
    (hG : Measurable G) (hH : Measurable H)
    (hd : d ∈ Icc (0:ℝ) Real.pi) (ht : 0 ≤ t) (hL : 0 ≤ L)
    (h0 : ∀ s ∈ Ioc (0:ℝ) Real.pi, 0 ≤ G s)
    (hcap : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ Y)
    (hcone : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ κ*s)
    (hbound : ∀ s ∈ Ioc (0:ℝ) Real.pi, |H s| ≤ L*s) :
    IntervalIntegrable (fun s => H s*(Real.exp (-(G s))*kernelCorrected d t s (G s))) volume 0 Real.pi := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
  let B := kernelWEnvelope d t Y
  let C := 2*|correctionH t| * (L*Real.pi+L*(Real.pi^2*κ/2))
  have hb : Integrable (fun s => (L*Real.pi)*B s+C) μ :=
    (((kernelWEnvelope_intervalIntegrable d t Y).1).const_mul (L*Real.pi)).add (integrable_const C)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  have hm : Measurable (fun s => H s*(Real.exp (-(G s))*kernelCorrected d t s (G s))) :=
    hH.mul ((Real.continuous_exp.measurable.comp hG.neg).mul (measurable_corrected_phase d t hG))
  refine hb.mono' hm.aestronglyMeasurable ?_
  have hmem := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) Real.pi) measurableSet_Ioc
  have hn (q : ℝ) : ∀ᵐ s ∂μ, s ≠ q := ae_restrict_of_ae (by
    rw [ae_iff]
    simpa only [not_ne_iff, setOf_eq_eq_singleton] using measure_singleton q)
  filter_upwards [hmem, hn d, hn (2*Real.pi-d)] with s hs hm hp
  rw [Real.norm_eq_abs, mul_comm (H s)]
  exact source_variation_kernel_bound hd hs ht hm hp (h0 s hs) (hcap s hs) (hcone s hs) hL (hbound s hs)

noncomputable def sourceDerivativeRow (G H : ℝ → ℝ) (d t : ℝ) : ℝ :=
  (1/(4*Real.pi*d^2*endpointWeight d))*
    (∫ s in (0:ℝ)..Real.pi, H s*(Real.exp (-(G s))*kernelCorrected d t s (G s)))

/-- Exactly (3.5), with scaled height direction d·v and unweighted source displacement H. -/
theorem normalized_joint_split {G H : ℝ → ℝ} {d t Y κ L v : ℝ}
    (hG : Measurable G) (hH : Measurable H) (hd : d ∈ Icc (0:ℝ) Real.pi) (hdp : 0 < d)
    (ht : 0 < t) (hY : 0 ≤ Y) (hL : 0 ≤ L)
    (h0 : ∀ s ∈ Ioc (0:ℝ) Real.pi, 0 ≤ G s)
    (hcap : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ Y)
    (hcone : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ κ*s)
    (hbound : ∀ s ∈ Ioc (0:ℝ) Real.pi, |H s| ≤ L*s) :
    ((1/(4*Real.pi))*(∫ s in (0:ℝ)..Real.pi, heightDerivativeNumerator d s (G s) t*(d*v)+
      H s*(Real.exp (-(G s))*kernelCorrected d t s (G s))))/(d^2*endpointWeight d) =
      -(boundaryMultiplier G d t/(d*endpointWeight d))*v +
      sourceDerivativeRow G H d t - d*(unnormalizedResidual G d t/(d^2*endpointWeight d))*v := by
  have hI := (((kernelW_bottom_intervalIntegrable d t ht).sub
      (weightedBoundary_intervalIntegrable hG hd ht.le h0 hcap)).sub
        (corrected_subgraph_fubini hG hd.1 hd.2 ht.le hY h0 hcap).1 :
      IntervalIntegrable (fun s => heightDerivativeNumerator d s (G s) t) volume 0 Real.pi)
  have hs := source_tangent_intervalIntegrable hG hH hd ht.le hL h0 hcap hcone hbound
  have hB := heightDerivative_boundary_balance hG hd ht hY h0 hcap
  have hIm : IntervalIntegrable (fun s => heightDerivativeNumerator d s (G s) t*(d*v))
      volume 0 Real.pi := hI.mul_const _
  rw [intervalIntegral.integral_add hIm hs, intervalIntegral.integral_mul_const]
  have hLw : 0 < endpointWeight d :=
    lt_of_lt_of_le zero_lt_one (endpointWeight_ge_one (⟨d,hd⟩ : PhaseInterval) hdp)
  unfold sourceDerivativeRow
  rw [mul_add, ← mul_assoc (1/(4*Real.pi)), hB]
  field_simp [Real.pi_pos.ne', hdp.ne', hLw.ne']
  ring

end VortexM2
#print axioms VortexM2.normalized_joint_split
