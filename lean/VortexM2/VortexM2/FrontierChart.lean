import VortexM2.RadialImmersion

namespace VortexM2
open Set Filter
open scoped Topology

theorem polarUnit_reflect_pi (t : ℝ) :
    polarUnit (Real.pi-t) = -Complex.conjLIE (polarUnit t) := by
  apply Complex.ext <;> simp [polarUnit,Real.cos_pi_sub,Real.sin_pi_sub]

theorem phase_polar_upper_half {t : ℝ} (ht : t∈Ioo (0:ℝ) Real.pi) :
    phase (polarUnit t) = min (2*t) (2*Real.pi-2*t) := by
  by_cases h : t ≤ Real.pi/2
  · rw [min_eq_left (by linarith)]
    exact (phase_polar (θ:=t) (by simpa [abs_of_nonneg ht.1.le] using h)).trans (by rw [abs_of_nonneg ht.1.le])
  · have h' : Real.pi-t∈Icc (0:ℝ) (Real.pi/2) := ⟨by linarith [ht.2],by linarith [lt_of_not_ge h]⟩
    have he : polarUnit t = -Complex.conjLIE (polarUnit (Real.pi-t)) := by
      simpa only [show Real.pi-(Real.pi-t)=t by ring] using polarUnit_reflect_pi (Real.pi-t)
    rw [he,phase_neg,show phase (Complex.conjLIE (polarUnit (Real.pi-t))) = phase (polarUnit (Real.pi-t)) by simp [phase],
      min_eq_right (by linarith [lt_of_not_ge h])]
    have hh := phase_polar (θ:=Real.pi-t) (by simpa [abs_of_nonneg h'.1] using h'.2)
    simpa only [polarUnit,abs_of_nonneg h'.1,mul_sub] using hh

theorem quadrantParam_eq_boundaryPoint {G : ℝ → ℝ} {t : ℝ} (ht : t∈Ioo (0:ℝ) Real.pi) :
    quadrantBoundaryParam G t = boundaryPoint G (polarUnit t) := by
  unfold quadrantBoundaryParam seamProfile boundaryPoint patchRadius
  rw [direction_unit (polarUnit_norm _),phase_polar_upper_half ht]

theorem quadrantParam_frontier {G : ℝ → ℝ} (hG : Continuous G) {t : ℝ}
    (ht : t∈Ioo (0:ℝ) Real.pi) : quadrantBoundaryParam G t ∈ frontier (patch G) := by
  rw [quadrantParam_eq_boundaryPoint ht]
  exact boundaryPoint_frontier hG (polarUnit_norm _)

theorem quadrantParam_arg (G : ℝ → ℝ) {t : ℝ} (ht : t∈Ioo (0:ℝ) Real.pi) :
    Complex.arg (quadrantBoundaryParam G t) = t := by
  unfold quadrantBoundaryParam
  rw [Complex.arg_real_mul _ (Real.exp_pos _)]
  have he : polarUnit t = (Real.cos t : ℂ)+(Real.sin t : ℂ)*Complex.I := by
    apply Complex.ext <;> simp only [polarUnit,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,mul_one,sub_zero,add_zero,zero_add]
  rw [he]
  simpa only [Complex.ofReal_cos,Complex.ofReal_sin] using
    (Complex.arg_cos_add_sin_mul_I (θ:=t) ⟨by linarith [ht.1,Real.pi_pos],ht.2.le⟩)

theorem quadrantParam_reconstruct {G : ℝ → ℝ} (hG : Continuous G) {w : ℂ}
    (hw : w∈frontier (patch G)) (ha : Complex.arg w∈Ioo (0:ℝ) Real.pi) :
    quadrantBoundaryParam G (Complex.arg w) = w := by
  have hn : ‖w‖ = patchRadius G w := by rwa [patch_frontier_eq hG] at hw
  have hp : 0 < ‖w‖ := hn ▸ Real.exp_pos _
  have hrep : w = (‖w‖ : ℂ) * polarUnit (Complex.arg w) := by
    apply Complex.ext
    · rw [scaledPolar_re]; exact (Complex.norm_mul_cos_arg _).symm
    · rw [scaledPolar_im]; exact (Complex.norm_mul_sin_arg _).symm
  have hd : direction w = polarUnit (Complex.arg w) := by
    conv_lhs => rw [hrep]
    rw [direction_positive_mul hp,direction_unit (polarUnit_norm _)]
  rw [quadrantParam_eq_boundaryPoint ha]
  unfold boundaryPoint patchRadius
  rw [direction_unit (polarUnit_norm _),← hd]
  change ((patchRadius G w):ℂ) * direction w = w
  rw [← hn,hd,← hrep]

#print axioms quadrantParam_frontier
#print axioms quadrantParam_reconstruct
end VortexM2
