import VortexM2.ResidualIntegrable
import VortexM2.DiskPotential
import VortexM2.StreamKernelIdentity

open Set MeasureTheory
namespace VortexM2

noncomputable def streamTrace (G : ℝ → ℝ) (d t : ℝ) : ℝ :=
  (1/(4*Real.pi)) * (∫ s in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..G s,
    Real.exp (-y) * kernelW d t s y)

theorem fixedSubgraph_integral_eq_product {G : ℝ → ℝ} {Y : ℝ}
    (hG : Measurable G)
    (h0 : ∀ s ∈ Ioc (0 : ℝ) Real.pi, 0 ≤ G s)
    (hcap : ∀ s ∈ Ioc (0 : ℝ) Real.pi, G s ≤ Y)
    (F : ℝ × ℝ → ℝ)
    (hF : Integrable F (((volume : Measure ℝ).restrict (Ioc 0 Real.pi)).prod
      ((volume : Measure ℝ).restrict (Ioc 0 Y)))) :
    (∫ s in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..G s, F (s,y)) =
      ∫ p, {p : ℝ × ℝ | p.2 ≤ G p.1}.indicator F p
        ∂(((volume : Measure ℝ).restrict (Ioc 0 Real.pi)).prod
          ((volume : Measure ℝ).restrict (Ioc 0 Y))) := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Y)
  let K : Set (ℝ × ℝ) := {p | p.2 ≤ G p.1}
  let J := K.indicator F
  have hK : MeasurableSet K := measurableSet_le measurable_snd (hG.comp measurable_fst)
  have hi : Integrable J (μ.prod ν) := hF.indicator hK
  have hmem := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) Real.pi) measurableSet_Ioc
  have he : (fun s => ∫ y, J (s,y) ∂ν) =ᵐ[μ] (fun s => ∫ y in (0:ℝ)..G s, F (s,y)) := by
    filter_upwards [hmem] with s hs
    have hset : (Iic (G s) ∩ Ioc 0 Y : Set ℝ) = Ioc 0 (G s) := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨hyG,hy0,_⟩ => ⟨hy0,hyG⟩,
        fun ⟨hy0,hyG⟩ => ⟨hyG,hy0,hyG.trans (hcap s hs)⟩⟩
    change (∫ y, (Iic (G s)).indicator (fun y => F (s,y)) y ∂ν) = _
    rw [integral_indicator measurableSet_Iic, intervalIntegral.integral_of_le (h0 s hs)]
    dsimp [ν]
    rw [Measure.restrict_restrict measurableSet_Iic, hset]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  change (∫ s, (∫ y in (0:ℝ)..G s,F (s,y)) ∂μ) = ∫ p, J p ∂(μ.prod ν)
  rw [← integral_congr_ae he, integral_prod J hi]

theorem residual_eq_streamTrace_sub {G : ℝ → ℝ} {d t Y : ℝ}
    (hG : Measurable G) (hd0 : 0 ≤ d) (hdπ : d ≤ Real.pi) (ht : 0 ≤ t) (hY : 0 ≤ Y)
    (h0 : ∀ s ∈ Ioc (0:ℝ) Real.pi, 0 ≤ G s)
    (hcap : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ Y) :
    unnormalizedResidual G d t = streamTrace G d t - correctionH t * angularMoment G := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Real.pi)
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) Y)
  let A : ℝ × ℝ → ℝ := fun p => Real.exp (-p.2)*kernelCorrected d t p.1 p.2
  let W : ℝ × ℝ → ℝ := fun p => Real.exp (-p.2)*kernelW d t p.1 p.2
  let U : ℝ × ℝ → ℝ := fun p => Real.exp (-p.2)*kernelU p.1 p.2
  let K : Set (ℝ × ℝ) := {p | p.2 ≤ G p.1}
  have hK : MeasurableSet K := measurableSet_le measurable_snd (hG.comp measurable_fst)
  have hA : Integrable A (μ.prod ν) := kernelCorrected_weighted_rectangle hd0 hdπ ht hY
  have hU : Integrable U (μ.prod ν) := angular_integrand_rectangle_integrable
  have he (p : ℝ × ℝ) : A p = W p - (2*correctionH t)*U p := by
    simp only [A,W,U,kernelCorrected]
    ring
  have hW : Integrable W (μ.prod ν) := ((hA.add (hU.const_mul (2*correctionH t)))).congr <|
    ae_of_all _ (fun p => by simp only [he, Pi.add_apply]; ring)
  have hsplit : (∫ p, K.indicator A p ∂(μ.prod ν)) =
      (∫ p, K.indicator W p ∂(μ.prod ν)) -
        (2*correctionH t)*(∫ p, K.indicator U p ∂(μ.prod ν)) := by
    have heq : K.indicator A =
        fun p => K.indicator W p - (2*correctionH t)*K.indicator U p := by
      funext p
      by_cases hp : p ∈ K
      · simpa only [indicator_of_mem hp] using he p
      · simp [indicator_of_not_mem hp]
    rw [heq, integral_sub (hW.indicator hK) ((hU.indicator hK).const_mul _), integral_const_mul]
  unfold unnormalizedResidual streamTrace angularMoment
  rw [fixedSubgraph_integral_eq_product hG h0 hcap A hA,
    fixedSubgraph_integral_eq_product hG h0 hcap W hW,
    fixedSubgraph_integral_eq_product hG h0 hcap U hU]
  change (1/(4*Real.pi)) * (∫ p, K.indicator A p ∂(μ.prod ν)) = _
  rw [hsplit]
  ring

noncomputable def patchStream (D : Set ℂ) (z : ℂ) : ℝ :=
  (1/(2*Real.pi)) * ∫ w in D, Real.log ‖z-w‖

theorem patchStream_disk_split {D : Set ℂ} (hD : MeasurableSet D)
    (hDB : D ⊆ Metric.ball (0 : ℂ) 1) (z : ℂ) :
    patchStream D z =
      patchStream (Metric.ball (0 : ℂ) 1) z -
        patchStream (Metric.ball (0 : ℂ) 1 \ D) z := by
  unfold patchStream
  rw [integral_diff hD (log_norm_integrableOn_of_bounded measurableSet_ball Metric.isBounded_ball z) hDB]
  ring

theorem disk_corrected_stream_difference {D : Set ℂ} (hD : MeasurableSet D)
    (hDB : D ⊆ Metric.ball (0 : ℂ) 1) {G : ℝ → ℝ} {d t : ℝ} (ht : 0 ≤ t)
    (hmiss : patchStream (Metric.ball (0 : ℂ) 1 \ D) (expPolar (t/2) (d/2)) -
      patchStream (Metric.ball (0 : ℂ) 1 \ D) 1 = -streamTrace G d t / 4) :
    (patchStream D (expPolar (t/2) (d/2)) -
      angularVelocity G * ‖expPolar (t/2) (d/2)‖^2 / 2) -
      (patchStream D 1 - angularVelocity G / 2) =
      (streamTrace G d t - correctionH t * angularMoment G) / 4 := by
  let B := Metric.ball (0 : ℂ) 1
  let z := expPolar (t/2) (d/2)
  have hz : ‖z‖ = Real.exp (-(t/2)) := norm_expPolar _ _
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ (Real.exp_pos _).ne')
  have hz1 : ‖z‖≤1 := by rw [hz,← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hn : ‖z‖^2=Real.exp (-t) := by
    rw [hz, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hdisk : patchStream B z=(Real.exp (-t)-1)/4 := by
    unfold patchStream
    change (1/(2*Real.pi)) * (∫ w in Metric.ball (0 : ℂ) 1, Real.log ‖z-w‖) = _
    rw [disk_log_potential z hz0 hz1, hn]
    field_simp [Real.pi_ne_zero]
  have hdisk1 : patchStream B 1 = 0 := by
    unfold patchStream
    change (1/(2*Real.pi)) * (∫ w in Metric.ball (0 : ℂ) 1, Real.log ‖(1 : ℂ)-w‖) = _
    rw [disk_log_potential 1 one_ne_zero (by simp)]
    simp
  change (patchStream D z - angularVelocity G*‖z‖^2/2) -
    (patchStream D 1 - angularVelocity G/2) = _
  rw [patchStream_disk_split hD hDB z, patchStream_disk_split hD hDB 1, hdisk, hdisk1, hn]
  change patchStream (B \ D) z - patchStream (B \ D) 1 = _ at hmiss
  have hdif : patchStream (B \ D) z =
    patchStream (B \ D) 1 - streamTrace G d t/4 := by linarith
  rw [hdif]
  unfold angularVelocity correctionH
  ring

#print axioms residual_eq_streamTrace_sub
#print axioms disk_corrected_stream_difference
end VortexM2
