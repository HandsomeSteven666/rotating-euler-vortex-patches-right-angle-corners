import VortexM2.PanelTraceResponse
import VortexM2.AtlasGraph

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

theorem graph_complex_deriv (A : Wall.Poly) (ha : complexCenterArg z ∈ Complex.slitPlane)
    (hn : 1-Complex.log (complexCenterArg z) ≠ 0) :
    HasDerivAt (Atlas.graph A) ((1-z/(Real.pi:ℂ))*response A (complexCenterZ z)) z := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hA_ne : complexCenterA z ≠ 0 := by
    intro h0
    have : complexCenterArg z = 0 := by unfold complexCenterArg; rw [h0]; simp
    rw [this] at ha
    exact Complex.zero_not_mem_slitPlane ha
  have hA : HasDerivAt complexCenterA (1 - z / (Real.pi : ℂ)) z := by
    have h1 := (hasDerivAt_id z).mul ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).div_const (2 * (Real.pi : ℂ))))
    exact h1.congr_deriv (by field_simp [hpi]; ring)
  have hArg : HasDerivAt complexCenterArg ((2 / (Real.pi : ℂ)) * (1 - z / (Real.pi : ℂ))) z := by
    have h1 := ((hasDerivAt_const z (2 : ℂ)).mul hA).div_const (Real.pi : ℂ)
    exact h1.congr_deriv (by ring)
  have hLog : HasDerivAt (fun w => Complex.log (complexCenterArg w))
      (((2 / (Real.pi : ℂ)) * (1 - z / (Real.pi : ℂ))) / complexCenterArg z) z :=
    hArg.clog ha
  have hDen : HasDerivAt (fun w => 1 - Complex.log (complexCenterArg w))
      (-(((2 / (Real.pi : ℂ)) * (1 - z / (Real.pi : ℂ))) / complexCenterArg z)) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).sub hLog
  have hZ : HasDerivAt complexCenterZ
      (complexCenterZ z ^ 2 * ((1 - z / (Real.pi : ℂ)) / complexCenterA z)) z := by
    have h1 := hDen.inv hn
    unfold complexCenterZ
    refine h1.congr_deriv ?_
    unfold complexCenterArg at hn ⊢
    have hArg_ne : (2 * complexCenterA z / (Real.pi : ℂ)) ≠ 0 := by
      intro h0; exact Complex.zero_not_mem_slitPlane (h0 ▸ ha)
    rw [inv_pow]
    field_simp [hpi, hA_ne, hn, hArg_ne]
    ring
  have hq := (Disk.q_holo A (complexCenterZ z)).differentiableAt.hasDerivAt.comp z hZ
  refine (hA.mul hq).congr_deriv ?_
  simp only [Function.comp_apply,response]
  field_simp [hA_ne]
  ring

end
end VortexM2.PanelTrace
