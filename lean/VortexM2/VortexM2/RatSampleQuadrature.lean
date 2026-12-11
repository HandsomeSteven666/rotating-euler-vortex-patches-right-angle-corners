import VortexM2.RatTraceConditions
import VortexM2.RatContributionSound
import VortexM2.ConcreteTraceGauss

open Set Finset
namespace VortexM2
open RatInterval MeasureTheory

noncomputable def sampledTrace (s : ℝ) : ℝ :=
  realRegTrace firstObservationPoint (initialNewtonProfile firstObservationPoint)
    (deriv initialNewtonProfile firstObservationPoint) s

noncomputable def sampledIntegral : ℝ :=
  ∫ s in (3/2-1/32768:ℝ)..(3/2+1/32768:ℝ), sampledTrace s

def sampledQuadGrid : RatInterval :=
  sumGrid 96 (fun k => if hk : k<32 then firstSourceContributionGrid ⟨k,hk⟩ else point 0) 32

def sampledIntegralGrid : RatInterval := sampledQuadGrid.widen (1/10^17)

theorem firstSourceContribution_sound (i : Fin 32) (h : SourceTraceConditions i) :
    (firstSourceContributionGrid i).Encloses ((1/16384:ℝ)*(gauss32Weight i*sampledTrace (firstSourceNode i))) :=
  encloses_mulGrid (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using encloses_point (1/16384))
    (encloses_mulGrid (gaussWeightGrid_sound i) (sourceTraceGrid_sound i h) 96) 96

theorem sampledQuadGrid_sound (h : ∀ i : Fin 32, SourceTraceConditions i) :
    sampledQuadGrid.Encloses ((1/16384:ℝ) * ∑ i : Fin 32, gauss32Weight i*sampledTrace (firstSourceNode i)) := by
  rw [Finset.mul_sum]
  rw [Finset.sum_fin_eq_sum_range]
  unfold sampledQuadGrid
  apply encloses_sumGrid
  intro k hk
  simpa only [dif_pos hk] using firstSourceContribution_sound ⟨k,hk⟩ (h _)

theorem sampledIntegral_error :
    |sampledIntegral-(1/16384:ℝ) * ∑ i : Fin 32, gauss32Weight i*sampledTrace (firstSourceNode i)|≤1/10^17 := by
  have hL : (11/10:ℝ) ∈ Ioc (1:ℝ) (6/5) := by norm_num
  have h := firstRegularTrace_gauss_concrete hL
  dsimp at h
  have he : Real.pi*Real.exp (1-(11/10:ℝ))=firstObservationPoint := by norm_num [firstObservationPoint]
  rw [he,show (2:ℝ)*(1/32768)=1/16384 by norm_num] at h
  simpa only [sampledTrace,sampledIntegral,firstSourceNode] using h

theorem sampledIntegralGrid_sound (h : ∀ i : Fin 32, SourceTraceConditions i) :
    sampledIntegralGrid.Encloses sampledIntegral := by
  apply encloses_widen (sampledQuadGrid_sound h)
  push_cast
  exact sampledIntegral_error

#print axioms sampledIntegralGrid_sound
end VortexM2
