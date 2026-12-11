import VortexM2.FirstActualGaussEnclosure

open Set
namespace VortexM2

/-- Quantitative principal log control on a certified right half-plane. -/
theorem complexLog_lipschitz_halfPlane {c : ℝ} (hc : 0<c) {x y : ℂ}
    (hx : c≤x.re) (hy : c≤y.re) :
    ‖Complex.log y-Complex.log x‖ ≤ c⁻¹*‖y-x‖ := by
  let S : Set ℂ := {z | c≤z.re}
  have hs : Convex ℝ S := convex_halfSpace_ge Complex.reCLM.toLinearMap.isLinear c
  have hmem (z : ℂ) (hz : z∈S) : z∈Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (hc.trans_le hz))
  have hbound (z : ℂ) (hz : z∈S) : ‖deriv Complex.log z‖≤c⁻¹ := by
    rw [(Complex.hasDerivAt_log (hmem z hz)).deriv,norm_inv]
    have hcz : c≤‖z‖ := hz.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
    exact (inv_le_inv₀ (hc.trans_le hcz) hc).2 hcz
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => Complex.differentiableAt_log (hmem z hz)) hbound hs hx hy

theorem complex_log_magnitude_of_near {c : ℝ} (hc : 0<c) {x y : ℂ}
    (hx : c≤x.re) (hy : c≤y.re) :
    ‖Complex.log y‖ ≤ ‖Complex.log x‖+c⁻¹*‖y-x‖ := by
  calc
    _ = ‖Complex.log x+(Complex.log y-Complex.log x)‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (complexLog_lipschitz_halfPlane hc hx hy) _)

#print axioms complexLog_lipschitz_halfPlane
end VortexM2
