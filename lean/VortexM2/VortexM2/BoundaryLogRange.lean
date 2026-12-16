import VortexM2.BoundaryLogLinear
import VortexM2.BoundaryLogModes

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

theorem modes_meas (hf : Measurable F) (m : ℕ) (h : ℝ) (j : ℕ) :
    Measurable (fun s => modes m F h s j) := by
  unfold modes
  apply Finset.measurable_sum
  intro k _
  have hc : Measurable (fun s => polarUnit (Orbit.angle m k s)) :=
    polarUnit_continuous.measurable.comp (show Continuous (Orbit.angle m k) by
      unfold Orbit.angle;fun_prop).measurable
  have hr : Measurable (fun s => (rad m (F s):ℂ)) := by unfold Primitive.rad;fun_prop
  unfold mode pole
  fun_prop

theorem modes_int (hm : 1 ≤ m) (hf : Measurable F) (hh : 0 < h) (j : ℕ) :
    IntegrableOn (fun s => modes m F h s j) (Ioi h) phaseMeasure := by
  refine (integrable_const (m:ℝ)).mono' (modes_meas hf _ _ _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae (regular_ae 0),ae_restrict_mem
    (μ:=phaseMeasure) (measurableSet_Ioi (a:=h))] with s hs ht
  rw [Real.norm_eq_abs]
  exact modes_le hm hs.1 hh (le_of_lt ht) F j

theorem density_far (hm : 1 ≤ m) (hd : 0 < d) (hs : s ∈ Ioc 0 Real.pi)
    (hl : 96*d < s) (F : ℝ → ℝ) (n : ℕ) :
    pureDensity m n F d s = (m:ℝ)/d^2 * combine (width m (96*d)) (mfoldPolarPoint m d (F d))
      (modes m F (96*d) s) n := by
  have hg := width_pos hm (by positivity : 0 < 96*d)
  simp only [pureDensity,if_pos hl]
  congr 1
  have hne (k : ℕ) : (rad m (F s):ℂ)-polarUnit (Orbit.angle m k s) ≠ 0 :=
    norm_pos_iff.mp ((width_pos hm hs.1).trans_le (separation hm hs k (x:=rad m (F s))
      (Real.exp_pos _).le))
  simp_rw [fun k => far_modes hg (hne k)]
  exact combine_sum _ _ (fun k j =>
    (mode (width m (96*d)) (polarUnit (Orbit.angle m k s)) (rad m (F s)) j).re) _ _

end
end VortexM2.BoundaryLog
