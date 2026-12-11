import VortexM2.DiskPotentialPolar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

open Set MeasureTheory
namespace VortexM2

noncomputable def missingDisk (G : ℝ → ℝ) : Set ℂ :=
  Metric.ball (0 : ℂ) 1 \ patch G

def firstQuadrant : Set ℂ := {z | 0 < z.re ∧ 0 < z.im}

theorem firstQuadrant_measurable : MeasurableSet firstQuadrant := by
  exact (isOpen_lt continuous_const Complex.continuous_re).measurableSet.inter
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet

theorem missingDisk_measurable {G : ℝ → ℝ} (hG : Continuous G) :
    MeasurableSet (missingDisk G) :=
  measurableSet_ball.diff (patch_isOpen hG).measurableSet

theorem missingDisk_neg (G : ℝ → ℝ) (z : ℂ) :
    -z ∈ missingDisk G ↔ z ∈ missingDisk G := by
  simp only [missingDisk, mem_diff, Metric.mem_ball, dist_zero_right, norm_neg]
  rw [← patch_central G z]

theorem patch_conj (G : ℝ → ℝ) (z : ℂ) :
    Complex.conjLIE z ∈ patch G ↔ z ∈ patch G := by
  have he : (starRingEnd ℂ) z / (↑‖z‖ : ℂ) = (starRingEnd ℂ) (z / (↑‖z‖ : ℂ)) := by
    simp only [map_div₀, Complex.conj_ofReal]
  simp only [Complex.conjLIE_apply, patch, mem_setOf_eq, patchRadius, direction,
    Complex.norm_conj, phase, he, Complex.conj_re]

theorem missingDisk_conj (G : ℝ → ℝ) (z : ℂ) :
    Complex.conjLIE z ∈ missingDisk G ↔ z ∈ missingDisk G := by
  simp only [missingDisk, mem_diff, Metric.mem_ball, dist_zero_right, Complex.conjLIE_apply,
    Complex.norm_conj]
  rw [← Complex.conjLIE_apply, patch_conj]

theorem missingDisk_scaledPolar_iff {G : ℝ → ℝ} {r θ : ℝ}
    (hr : 0 < r) (hθ : |θ| ≤ Real.pi / 2) :
    (r : ℂ) * polarUnit θ ∈ missingDisk G ↔ cornerRadius G |θ| ≤ r ∧ r < 1 := by
  simp only [missingDisk, mem_diff, Metric.mem_ball, dist_zero_right, norm_mul,
    polarUnit_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    scaledPolar_mem_patch_iff hr hθ, not_lt]
  exact and_comm

theorem quadrant_polar_iff (p : ℝ × ℝ) (hp : p ∈ _root_.polarCoord.target) :
    Complex.polarCoord.symm p ∈ firstQuadrant ↔ 0 < p.2 ∧ p.2 < Real.pi/2 := by
  obtain ⟨r,θ⟩ := p
  have hr : 0 < r := hp.1
  have ha : -Real.pi < θ := hp.2.1
  have hb : θ < Real.pi := hp.2.2
  rw [complex_polar_as_unit]
  change 0 < ((r : ℂ)*polarUnit θ).re ∧ 0 < ((r : ℂ)*polarUnit θ).im ↔ _
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    polarUnit, zero_mul, sub_zero, add_zero, mul_pos_iff_of_pos_left hr]
  constructor
  · rintro ⟨hc,hs⟩
    have hθ : 0 < θ := by
      by_contra! h
      have hsin : 0 ≤ Real.sin (-θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hsin
      linarith
    refine ⟨hθ, ?_⟩
    by_contra! h
    have hcos := Real.strictAntiOn_cos
      (show Real.pi/2 ∈ Icc (0 : ℝ) Real.pi by constructor <;> linarith [Real.pi_pos])
      (show θ ∈ Icc (0 : ℝ) Real.pi by exact ⟨hθ.le,hb.le⟩)
    have hle : Real.cos θ ≤ Real.cos (Real.pi/2) := by
      rcases eq_or_lt_of_le h with h | h
      · simp [h]
      · exact (hcos h).le
    rw [Real.cos_pi_div_two] at hle
    linarith
  · rintro ⟨hθ,hhalf⟩
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hhalf⟩,
      Real.sin_pos_of_pos_of_lt_pi hθ hb⟩

#print axioms quadrant_polar_iff
#print axioms missingDisk_scaledPolar_iff
end VortexM2
