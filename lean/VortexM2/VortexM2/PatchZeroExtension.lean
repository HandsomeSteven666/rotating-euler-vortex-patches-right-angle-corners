import VortexM2.ZeroExtensionGeometry

open Set MeasureTheory Filter Topology
open scoped NNReal
namespace VortexM2
set_option maxHeartbeats 700000

noncomputable def patchStreamZeroExtension (G : ℝ → ℝ) : ℂ → ℝ :=
  (patch G).indicator (fun z => correctedPatchStream G z - correctedPatchStream G 1)

theorem lipschitzWith_of_closedBall_zeroOutside
    {f : ℂ → ℝ} {R : ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Metric.closedBall 0 R))
    (hz : ∀ w : ℂ, w ∉ Metric.ball 0 R → f w=0) : LipschitzWith K f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : x ∈ Metric.ball (0 : ℂ) R
  · by_cases hy : y ∈ Metric.ball (0 : ℂ) R
    · exact hf.dist_le_mul _ (Metric.ball_subset_closedBall hx) _ (Metric.ball_subset_closedBall hy)
    · obtain ⟨w,hw,_,hwd⟩ := segment_hits_frontier (Metric.ball (0 : ℂ) R) hx hy
      have hwb : w ∉ Metric.ball (0 : ℂ) R := by
        rw [frontier, Metric.isOpen_ball.interior_eq] at hw
        exact hw.2
      have hwC : w ∈ Metric.closedBall (0 : ℂ) R := Metric.closure_ball_subset_closedBall hw.1
      rw [hz y hy, ← hz w hwb]
      exact (hf.dist_le_mul _ (Metric.ball_subset_closedBall hx) _ hwC).trans
        (mul_le_mul_of_nonneg_left hwd K.coe_nonneg)
  · by_cases hy : y ∈ Metric.ball (0 : ℂ) R
    · obtain ⟨w,hw,_,hwd⟩ := segment_hits_frontier (Metric.ball (0 : ℂ) R) hy hx
      have hwb : w ∉ Metric.ball (0 : ℂ) R := by
        rw [frontier, Metric.isOpen_ball.interior_eq] at hw
        exact hw.2
      have hwC : w ∈ Metric.closedBall (0 : ℂ) R := Metric.closure_ball_subset_closedBall hw.1
      rw [hz x hx, ← hz w hwb, dist_comm (f w) (f y), dist_comm x y]
      exact (hf.dist_le_mul _ (Metric.ball_subset_closedBall hy) _ hwC).trans
        (mul_le_mul_of_nonneg_left hwd K.coe_nonneg)
    · rw [hz x hx, hz y hy, dist_self]
      positivity

theorem patchZeroExtension_lipschitz {G : ℝ → ℝ} (hG : Continuous G)
    (hsub : patch G ⊆ Metric.ball (0 : ℂ) 1)
    (hfront : ∀ z ∈ frontier (patch G), correctedPatchStream G z = correctedPatchStream G 1) :
    ∃ K : ℝ≥0, LipschitzWith K (patchStreamZeroExtension G) := by
  have hB : Bornology.IsBounded (patch G) := Metric.isBounded_ball.subset hsub
  have hvbound : ∀ y∈patch G, ‖y‖ ≤ 1 := by
    intro y hy
    have h := hsub hy
    rw [Metric.mem_ball, dist_zero_right] at h
    exact h.le
  obtain ⟨C,hC,hV⟩ := velocity_bounded_on_spatial_ball (A := (2:ℝ))
    (patch_isOpen hG) hvbound (angularVelocity G)
  let K : ℝ≥0 := ⟨2*(C+|angularVelocity G| * 2), by positivity⟩
  refine ⟨K, lipschitzWith_of_closedBall_zeroOutside (R := (2:ℝ)) ?_ ?_⟩
  · unfold patchStreamZeroExtension
    apply indicator_lipschitzOn_of_zero_frontier (convex_closedBall (0:ℂ) (2:ℝ))
    · apply (convex_closedBall (0:ℂ) (2:ℝ)).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
        (fun z _ => ((correctedPatchStream_hasFDerivAt hG hB z).sub_const
          (correctedPatchStream G 1)).hasFDerivWithinAt)
      intro z hz
      rw [← NNReal.coe_le_coe]
      have hz2 : ‖z‖≤2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
      apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
      intro w
      rw [correctedPatchDerivative_eval hG hB,perpPairCLM_apply,Real.norm_eq_abs]
      let v := velocity (patch G) (angularVelocity G) 0 z -
        (angularVelocity G : ℂ)*Complex.I*z
      change |v.im*w.re-v.re*w.im| ≤ (K:ℝ)*‖w‖
      have hv : ‖v‖≤C+|angularVelocity G| * 2 := by
        apply (norm_sub_le _ _).trans
        rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
        exact add_le_add (hV 0 z hz2) (mul_le_mul_of_nonneg_left hz2 (abs_nonneg _))
      calc
        _ ≤ |v.im*w.re| + |v.re*w.im| := abs_sub _ _
        _ = |v.im| * |w.re| + |v.re| * |w.im| := by rw [abs_mul,abs_mul]
        _ ≤ ‖v‖*‖w‖+‖v‖*‖w‖ :=
          add_le_add (mul_le_mul (Complex.abs_im_le_norm _) (Complex.abs_re_le_norm _)
            (abs_nonneg _) (norm_nonneg _)) (mul_le_mul (Complex.abs_re_le_norm _)
            (Complex.abs_im_le_norm _) (abs_nonneg _) (norm_nonneg _))
        _ ≤ (K:ℝ)*‖w‖ := by
          dsimp [K]
          linarith [mul_le_mul_of_nonneg_right hv (norm_nonneg w)]
    · intro w hw
      rw [hfront w hw.1, sub_self]
  · intro w hw
    apply indicator_of_not_mem _ _
    intro h
    apply hw
    have h1 : w ∈ Metric.ball (0 : ℂ) 1 := hsub h
    exact Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) h1

theorem patchZeroExtension_hasFDerivAt_offFrontier {G : ℝ → ℝ} (hG : Continuous G)
    (hB : Bornology.IsBounded (patch G)) {z : ℂ} (hz : z ∉ frontier (patch G)) :
    HasFDerivAt (patchStreamZeroExtension G)
      ((patch G).indicator (fun x => correctedPatchDerivative G x) z) z := by
  exact hasFDerivAt_indicator_off_frontier (patch_isOpen hG)
    ((correctedPatchStream_hasFDerivAt hG hB z).sub_const (correctedPatchStream G 1)) hz

#print axioms patchZeroExtension_lipschitz
#print axioms patchZeroExtension_hasFDerivAt_offFrontier
end VortexM2
