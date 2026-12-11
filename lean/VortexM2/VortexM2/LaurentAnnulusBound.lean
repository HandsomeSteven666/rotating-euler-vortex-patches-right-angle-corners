import VortexM2.ComplexProfileExtension

open Set MeasureTheory Complex
open scoped Topology
namespace VortexM2

noncomputable def annularCoeff (H : ℂ→ℂ) (ρ : ℝ) (k : ℤ) : ℂ :=
  (1/(2*(Real.pi:ℂ)*Complex.I))*circleIntegral (fun z => H z*z^(-(k+1))) 0 ρ

theorem annularCoeff_radius_eq {H : ℂ→ℂ} {r R : ℝ} (hr : 0<r) (hR : r≤R)
    (hH : AnalyticOnNhd ℂ H (Metric.closedBall (0:ℂ) R \ Metric.ball (0:ℂ) r))
    (k : ℤ) : annularCoeff H R k = annularCoeff H r k := by
  have han : AnalyticOnNhd ℂ (fun z => H z*z^(-(k+1)))
      (Metric.closedBall (0:ℂ) R \ Metric.ball (0:ℂ) r) := by
    intro z hz
    have hze : z≠0 := by
      intro h
      exact hz.2 (h.symm ▸ Metric.mem_ball_self hr)
    exact (hH z hz).mul (analyticAt_id.fun_zpow (show id z≠0 from hze))
  have hh := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    (c:=(0:ℂ)) hr hR countable_empty han.continuousOn
    (fun z hz => (han z ⟨Metric.ball_subset_closedBall hz.1.1,
      fun h => hz.1.2 (Metric.ball_subset_closedBall h)⟩).differentiableAt)
  unfold annularCoeff
  rw [hh]

theorem annularCoeff_norm_bound {H : ℂ→ℂ} {ρ M : ℝ} (hρ : 0<ρ)
    (hH : ∀ z∈Metric.sphere (0:ℂ) ρ, ‖H z‖≤M) (k : ℤ) :
    ‖annularCoeff H ρ k‖ ≤ M*ρ^(-k) := by
  have hi := circleIntegral.norm_integral_le_of_norm_le_const
    (c:=(0:ℂ)) (R:=ρ) (C:=M*ρ^(-(k+1)))
      (f:=fun z => H z*z^(-(k+1))) hρ.le
    (fun z hz => by
      have hh : ‖z‖=ρ := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
      rw [norm_mul,norm_zpow,hh]
      exact mul_le_mul_of_nonneg_right (hH z hz) (by positivity))
  unfold annularCoeff
  rw [norm_mul,norm_div,norm_one,norm_mul,norm_mul,norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_I,mul_one]
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
  have he : ρ*ρ^(-(k+1))=ρ^(-k) := by
    calc
      _ = ρ^(1:ℤ)*ρ^(-(k+1)) := by rw [zpow_one]
      _ = ρ^(-k) := by rw [← zpow_add₀ hρ.ne']; congr 1; omega
  calc
    _ = M*(ρ*ρ^(-(k+1))) := by
      field_simp [Real.pi_ne_zero]
      ring
    _ = _ := by rw [he]

#print axioms annularCoeff_radius_eq
#print axioms annularCoeff_norm_bound
end VortexM2
