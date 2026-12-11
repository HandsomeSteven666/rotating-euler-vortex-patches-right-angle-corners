import VortexM2.BoundaryLogLimit

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

noncomputable def signedPolarBoundaryLog (d t s : ℝ) : ℝ :=
  let z := expPolar (t/2) (d/2)
  let y := initialNewtonProfile s
  let L := fun q => Real.log ‖z-expPolar (y/2) (q/2)‖
  L s+L (s+2*Real.pi)-L (-s)-L (2*Real.pi-s)

theorem initial_signedOrbit_boundary_log_limit {d t : ℝ} (hd : d∈Ioo (0:ℝ) Real.pi) :
    Tendsto (fun n => ∫ s in (0:ℝ)..Real.pi,
      ((1-s/Real.pi)*monoExpr newCoefficients (centerZ s))*
        signedRegPolarSource (streamSmoothingScale n) (expPolar (t/2) (d/2))
          (s,initialNewtonProfile s)) atTop
      (𝓝 (∫ s in (0:ℝ)..Real.pi,
      ((1-s/Real.pi)*monoExpr newCoefficients (centerZ s))*
        (Real.exp (-initialNewtonProfile s)*signedPolarBoundaryLog d t s))) := by
  let W := fun s => ((1-s/Real.pi)*monoExpr newCoefficients (centerZ s))*
    Real.exp (-initialNewtonProfile s)
  have hzero : ‖(0:WeightedBanach)‖ ≤ radius := by simp [radius]
  have hg := (newCenter_goodProfile 0 hzero).continuous
  have hW : ContinuousOn W (Icc (0:ℝ) Real.pi) :=
    initial_profile_derivExt_continuousOn.mul ((Real.continuous_exp.comp hg.neg).continuousOn)
  let w (A : ℝ→ℝ) := fun s => expPolar (t/2) (d/2) -
    expPolar (initialNewtonProfile s/2) (A s/2)
  let a₁ : ℝ→ℝ := id
  let a₂ := fun s => s+2*Real.pi
  let a₃ := fun s : ℝ => -s
  let a₄ := fun s => 2*Real.pi-s
  have h₁ : Continuous a₁ := continuous_id
  have h₂ : Continuous a₂ := continuous_id.add continuous_const
  have h₃ : Continuous a₃ := continuous_neg
  have h₄ : Continuous a₄ := continuous_const.sub continuous_id
  have arg₂ (s : ℝ) (hs : s∈Icc (0:ℝ) Real.pi) :
      -(2*Real.pi)<a₂ s/2-d/2 ∧ a₂ s/2-d/2<2*Real.pi ∧ a₂ s/2-d/2≠0 := by
    dsimp [a₂]
    refine ⟨by linarith [hs.1,hd.2,Real.pi_pos],by linarith [hs.2,hd.1,Real.pi_pos],?_⟩
    intro h; linarith [hs.1,hd.2,Real.pi_pos]
  have arg₃ (s : ℝ) (hs : s∈Icc (0:ℝ) Real.pi) :
      -(2*Real.pi)<a₃ s/2-d/2 ∧ a₃ s/2-d/2<2*Real.pi ∧ a₃ s/2-d/2≠0 := by
    dsimp [a₃]
    refine ⟨by linarith [hs.2,hd.2,Real.pi_pos],by linarith [hs.1,hd.1,Real.pi_pos],?_⟩
    intro h; linarith [hs.1,hd.1]
  have arg₄ (s : ℝ) (hs : s∈Icc (0:ℝ) Real.pi) :
      -(2*Real.pi)<a₄ s/2-d/2 ∧ a₄ s/2-d/2<2*Real.pi ∧ a₄ s/2-d/2≠0 := by
    dsimp [a₄]
    refine ⟨by linarith [hs.2,hd.2,Real.pi_pos],by linarith [hs.1,hd.1,Real.pi_pos],?_⟩
    intro h; linarith [hs.2,hd.2]
  have hi₁ : IntervalIntegrable (fun s => Real.log ‖w a₁ s‖) volume 0 Real.pi :=
    initial_direct_boundary_log_integrable (t:=t) hd
  have hi₂ := initial_other_boundary_log_integrable (t:=t) h₂ arg₂
  have hi₃ := initial_other_boundary_log_integrable (t:=t) h₃ arg₃
  have hi₄ := initial_other_boundary_log_integrable (t:=t) h₄ arg₄
  have hne₁ : ∀ᵐ s ∂(volume : Measure ℝ), s∈Ioc (0:ℝ) Real.pi → w a₁ s≠0 := by
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s≠d := by rw [ae_iff]; simp
    filter_upwards [hne] with s hsd hs
    exact expPolar_sub_ne_of_angle (by change -(2*Real.pi)<s/2-d/2; linarith [hs.1,hd.2,Real.pi_pos])
      (by change s/2-d/2<2*Real.pi; linarith [hs.2,hd.1,Real.pi_pos])
      (by change s/2-d/2≠0; intro h; exact hsd (by linarith))
  have hne (A : ℝ→ℝ) (ha : ∀ s∈Icc (0:ℝ) Real.pi,
      -(2*Real.pi)<A s/2-d/2 ∧ A s/2-d/2<2*Real.pi ∧ A s/2-d/2≠0) :
      ∀ᵐ s ∂(volume : Measure ℝ), s∈Ioc (0:ℝ) Real.pi → w A s≠0 :=
    ae_of_all _ fun s hs => by
      have hh := ha s (Ioc_subset_Icc_self hs)
      exact expPolar_sub_ne_of_angle hh.1 hh.2.1 hh.2.2
  let J (A : ℝ→ℝ) (n : ℕ) := fun s => W s*regularizedLog (streamSmoothingScale n) (w A s)
  let L (A : ℝ→ℝ) := fun s => W s*Real.log ‖w A s‖
  have hji (A : ℝ→ℝ) (ha : Continuous A) (n : ℕ) :
      IntervalIntegrable (J A n) volume 0 Real.pi :=
    (hW.mul (((regularizedLog_continuous (streamSmoothingScale_pos n)).comp
      (initial_boundary_composed_continuous d t ha)).continuousOn)).intervalIntegrable_of_Icc Real.pi_pos.le
  have hli (A : ℝ→ℝ) (hi : IntervalIntegrable (fun s => Real.log ‖w A s‖) volume 0 Real.pi) :
      IntervalIntegrable (L A) volume 0 Real.pi := by
    have hh := hi.mul_continuousOn (by simpa only [uIcc_of_le Real.pi_pos.le] using hW)
    simpa only [L,mul_comm] using hh
  have hh₁ := weighted_regularized_boundary_tendsto hW (initial_boundary_composed_continuous d t h₁) hi₁ hne₁
  have hh₂ := weighted_regularized_boundary_tendsto hW (initial_boundary_composed_continuous d t h₂) hi₂ (hne a₂ arg₂)
  have hh₃ := weighted_regularized_boundary_tendsto hW (initial_boundary_composed_continuous d t h₃) hi₃ (hne a₃ arg₃)
  have hh₄ := weighted_regularized_boundary_tendsto hW (initial_boundary_composed_continuous d t h₄) hi₄ (hne a₄ arg₄)
  have hh := ((hh₁.add hh₂).sub hh₃).sub hh₄
  convert hh using 1
  · funext n
    have hA := hji a₁ h₁ n
    have hB := hji a₂ h₂ n
    have hC := hji a₃ h₃ n
    have hD := hji a₄ h₄ n
    change _ = (∫ s in (0:ℝ)..Real.pi, J a₁ n s)+(∫ s in (0:ℝ)..Real.pi, J a₂ n s)-
      (∫ s in (0:ℝ)..Real.pi, J a₃ n s)-(∫ s in (0:ℝ)..Real.pi, J a₄ n s)
    rw [← intervalIntegral.integral_add hA hB,← intervalIntegral.integral_sub (hA.add hB) hC,
      ← intervalIntegral.integral_sub ((hA.add hB).sub hC) hD]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    dsimp [J,W,w,a₁,a₂,a₃,a₄,signedRegPolarSource,regPolarSource]
    ring
  · congr 1
    have hA := hli a₁ hi₁
    have hB := hli a₂ hi₂
    have hC := hli a₃ hi₃
    have hD := hli a₄ hi₄
    change _ = (∫ s in (0:ℝ)..Real.pi, L a₁ s)+(∫ s in (0:ℝ)..Real.pi, L a₂ s)-
      (∫ s in (0:ℝ)..Real.pi, L a₃ s)-(∫ s in (0:ℝ)..Real.pi, L a₄ s)
    rw [← intervalIntegral.integral_add hA hB,← intervalIntegral.integral_sub (hA.add hB) hC,
      ← intervalIntegral.integral_sub ((hA.add hB).sub hC) hD]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    dsimp [L,W,w,a₁,a₂,a₃,a₄,signedPolarBoundaryLog]
    ring

#print axioms initial_signedOrbit_boundary_log_limit
end VortexM2
