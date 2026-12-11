import VortexM2.MissingPolarGeometry
import VortexM2.PolarIntegralTransfer

open Set MeasureTheory
namespace VortexM2

theorem missing_quadrant_polar {G : ℝ → ℝ} (hG : Continuous G) (f : ℂ → ℝ)
    (hfm : Measurable f) (hf : IntegrableOn f (missingDisk G ∩ firstQuadrant)) :
    (∫ w in missingDisk G ∩ firstQuadrant, f w) =
      ∫ θ in Ioo (0 : ℝ) (Real.pi/2), ∫ r in Ico (cornerRadius G θ) 1,
        r * f ((r : ℂ) * polarUnit θ) := by
  let S := missingDisk G ∩ firstQuadrant
  let g := S.indicator f
  let Q := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  let B := Ioi (0 : ℝ) ×ˢ Ioo 0 (Real.pi/2)
  let K : Set (ℝ × ℝ) := {p | p.1 ∈ Ico (cornerRadius G p.2) 1}
  let F := fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ)*polarUnit p.2)
  let J := K.indicator F
  have hS : MeasurableSet S := (missingDisk_measurable hG).inter firstQuadrant_measurable
  have hQ : MeasurableSet Q := measurableSet_Ioi.prod measurableSet_Ioo
  have hB : MeasurableSet B := measurableSet_Ioi.prod measurableSet_Ioo
  have hBQ : B ⊆ Q := by
    intro p hp
    exact ⟨hp.1, ⟨by linarith [hp.2.1, Real.pi_pos], by linarith [hp.2.2, Real.pi_pos]⟩⟩
  have hg : Integrable g := (integrable_indicator_iff hS).2 hf
  have he : (fun p : ℝ × ℝ => p.1 * g (Complex.polarCoord.symm p)) =ᵐ[volume.restrict Q]
      B.indicator J := by
    filter_upwards [ae_restrict_mem hQ] with p hp
    have hmem : Complex.polarCoord.symm p ∈ S ↔ p ∈ B ∧ p ∈ K := by
      have hq := quadrant_polar_iff p hp
      constructor
      · rintro ⟨hm, hfirst⟩
        have hb : p ∈ B := ⟨hp.1,hq.mp hfirst⟩
        have ha : |p.2| = p.2 := abs_of_pos hb.2.1
        rw [complex_polar_as_unit, missingDisk_scaledPolar_iff hp.1
          (by rw [ha]; exact hb.2.2.le), ha] at hm
        exact ⟨hb, hm⟩
      · rintro ⟨hb,hk⟩
        have ha : |p.2| = p.2 := abs_of_pos hb.2.1
        refine ⟨?_,hq.mpr hb.2⟩
        rw [complex_polar_as_unit, missingDisk_scaledPolar_iff hp.1
          (by rw [ha]; exact hb.2.2.le), ha]
        exact hk
    change p.1 * S.indicator f (Complex.polarCoord.symm p) = B.indicator J p
    by_cases hb : p ∈ B
    · rw [indicator_of_mem hb]
      by_cases hk : p ∈ K
      · rw [indicator_of_mem (hmem.2 ⟨hb,hk⟩)]
        change p.1 * f (Complex.polarCoord.symm p) = K.indicator F p
        rw [indicator_of_mem hk, complex_polar_as_unit]
      · rw [indicator_of_not_mem (fun h => hk (hmem.1 h).2), mul_zero]
        exact (indicator_of_not_mem hk F).symm
    · rw [indicator_of_not_mem hb,
        indicator_of_not_mem (fun h => hb (hmem.1 h).1), mul_zero]
  have hJ : IntegrableOn J B := by
    have hp : IntegrableOn (fun p : ℝ × ℝ => p.1 * g (Complex.polarCoord.symm p)) Q :=
      polar_integrable_of_complex (hfm.indicator hS) hg
    have hh := (integrable_indicator_iff (μ := volume.restrict Q) hB).1
      (Integrable.congr hp he)
    simpa only [IntegrableOn, Measure.restrict_restrict hB, inter_eq_left.mpr hBQ] using hh
  calc
    (∫ w in S, f w) = ∫ w : ℂ, g w := by rw [integral_indicator hS]
    _ = ∫ p in Q, p.1*g (Complex.polarCoord.symm p) :=
      (Complex.integral_comp_polarCoord_symm g).symm
    _ = ∫ p in Q, B.indicator J p := integral_congr_ae he
    _ = ∫ p in B,J p := by
      rw [integral_indicator hB, Measure.restrict_restrict hB, inter_eq_left.mpr hBQ]
    _ = ∫ θ in Ioo (0 : ℝ) (Real.pi/2), ∫ r in Ioi (0 : ℝ), J (r,θ) := by
      change (∫ p in B, J p ∂((volume : Measure ℝ).prod volume)) = _
      change Integrable J (((volume : Measure ℝ).prod volume).restrict B) at hJ
      dsimp only [B] at hJ ⊢
      simp only [← Measure.prod_restrict] at hJ ⊢
      exact integral_prod_symm J hJ
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ (fun θ => ?_)
      change (∫ r in Ioi (0 : ℝ), (Ico (cornerRadius G θ) 1).indicator
        (fun r => r*f ((r : ℂ)*polarUnit θ)) r) = _
      rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
      have hr : Ico (cornerRadius G θ) 1 ⊆ Ioi 0 := by
        intro r h
        exact (Real.exp_pos _).trans_le h.1
      rw [inter_eq_left.mpr hr]

#print axioms missing_quadrant_polar
end VortexM2
