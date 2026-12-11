import VortexM2.MissingQuadrantPolar
import VortexM2.MissingPolarJacobian
import VortexM2.StreamOrbitIdentity

open Set MeasureTheory
namespace VortexM2
set_option maxHeartbeats 700000

theorem missing_quadrant_reparameterize {G : ℝ → ℝ} (hG : Continuous G)
    (hG0 : ∀ s ∈ Icc (0 : ℝ) Real.pi, 0 ≤ G s)
    (f : ℂ → ℝ) (hfm : Measurable f)
    (hf : IntegrableOn f (missingDisk G ∩ firstQuadrant))
    (hreg : ∀ᵐ θ ∂(volume : Measure ℝ).restrict (Ioo (0 : ℝ) (Real.pi/2)),
      ContinuousOn (fun r : ℝ => f ((r : ℂ)*polarUnit θ))
        (Icc (cornerRadius G θ) 1)) :
    (∫ w in missingDisk G ∩ firstQuadrant, f w) =
      (1/4) * (∫ s in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..G s,
        Real.exp (-y) * f (expPolar (y/2) (s/2))) := by
  let g := fun θ : ℝ => ∫ y in (0 : ℝ)..G (2*θ),
    Real.exp (-y) * f (expPolar (y/2) θ)
  rw [missing_quadrant_polar hG f hfm hf]
  have he :
      (∫ θ in Ioo (0 : ℝ) (Real.pi/2), ∫ r in Ico (cornerRadius G θ) 1,
        r * f ((r : ℂ) * polarUnit θ)) =
      ∫ θ in Ioo (0 : ℝ) (Real.pi/2), (1/2)*g θ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo, hreg] with θ hθ hcont
    have hn : 0 ≤ G (2*θ) := hG0 _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hc : cornerRadius G θ ≤ 1 := by
      rw [cornerRadius, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    let L := fun r : ℝ => r * f ((r : ℂ)*polarUnit θ)
    have hs : (Ico (cornerRadius G θ) 1 : Set ℝ) =ᵐ[(volume : Measure ℝ)]
        Ioc (cornerRadius G θ) 1 := Ico_ae_eq_Ioc
    change (∫ r in Ico (cornerRadius G θ) 1, L r) = (1/2)*g θ
    calc
      (∫ r in Ico (cornerRadius G θ) 1, L r) =
          ∫ r in Ioc (cornerRadius G θ) 1, L r := setIntegral_congr_set hs
      _ = ∫ r in cornerRadius G θ..1, L r := (intervalIntegral.integral_of_le hc).symm
      _ = (1/2)*g θ := by
        have hcont' : ContinuousOn (fun r : ℝ => f ((r : ℂ)*polarUnit θ))
            (Icc (Real.exp (-(G (2*θ)/2))) 1) := by simpa only [cornerRadius, neg_div] using hcont
        have hR := radial_log_substitution (fun r : ℝ => f ((r : ℂ)*polarUnit θ))
          (G (2*θ)) hn hcont'
        simpa only [L, g, cornerRadius, expPolar, neg_div] using hR
  have ho : (∫ θ in Ioo (0 : ℝ) (Real.pi/2), (1/2)*g θ) =
      (1/2)*(∫ θ in (0 : ℝ)..(Real.pi/2),g θ) := by
    let B := Ioo (0 : ℝ) (Real.pi/2)
    change (∫ θ, (1/2)*g θ ∂(volume.restrict B)) = _
    rw [integral_const_mul]
    congr 1
    exact (integral_Ioc_eq_integral_Ioo (x := 0) (y := Real.pi/2)
      (f := g) (μ := volume)).symm.trans
      (intervalIntegral.integral_of_le (show (0 : ℝ) ≤ Real.pi/2 by positivity)).symm
  have hh := angular_half_cell_substitution g
  rw [he, ho, hh]
  have hg :
      (∫ s in (0 : ℝ)..Real.pi, g (s/2)) =
        ∫ s in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..G s,
          Real.exp (-y)*f (expPolar (y/2) (s/2)) := by
    apply intervalIntegral.integral_congr
    intro s _
    simp only [g, show (2 : ℝ)*(s/2)=s by ring]
  rw [hg]
  ring

#print axioms missing_quadrant_reparameterize
end VortexM2
