import VortexM2.MfoldFlux
import VortexM2.MfoldRegularityInterface
import VortexM2.Tier1HighSymmetryClosure

open Set Filter Topology
namespace VortexM2.Sector
noncomputable section

structure Profile (G : ℝ → ℝ) : Prop where
  cont : Continuous G
  zero : G 0 = 0
  pos : ∀ t, 0 < t → t ≤ Real.pi → 0 < G t
  corner : HasDerivWithinAt G 1 (Ici 0) 0

variable {m : ℕ} {G : ℝ → ℝ}

theorem vertical (hm : 1 ≤ m) (g : Profile G) (d : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (H m G d) ((m:ℝ)^2 * fderiv ℝ (mfoldPolarStream m G (speed m G)) (d,t) (0,1)) t := by
  have hB := Metric.isBounded_ball.subset (patchM_subset_unit_ball hm g.zero g.pos)
  have hF := ((mfoldPolarStream_contDiff_one hm g.cont hB (speed m G)).differentiable
    (by norm_num) (d,t)).hasFDerivAt
  have hv : HasDerivAt (fun x : ℝ => (d,x)) (0,1) t :=
    (hasDerivAt_const t d).prodMk (hasDerivAt_id t)
  refine ((hF.comp_hasDerivAt t hv).const_mul ((m:ℝ)^2)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds ht] with y hy
  exact (reduction hm g.cont g.zero g.pos d hy.le).symm

theorem weak (hm : 1 ≤ m) (g : Profile G)
    (hz : ∀ d ∈ Ioc (0:ℝ) Real.pi, H m G d (G d) = 0) :
    IsRotatingEulerWeak (patchM m G) (speed m G) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  apply patchM_weakEuler_of_sector_eq hm g.cont g.zero g.pos
  intro d hd
  exact (mul_eq_zero.mp ((reduction hm g.cont g.zero g.pos d (g.pos d hd.1 hd.2).le).trans
    (hz d hd))).resolve_left (by positivity)

theorem strict (hm : 2 ≤ m) (g : Profile G)
    (hz : ∀ d ∈ Ioc (0:ℝ) Real.pi, H m G d (G d) = 0)
    (ht : ∀ d ∈ Ioc (0:ℝ) Real.pi, deriv (H m G d) (G d) ≠ 0) :
    CertifiedMfoldRightAnglePatch m G (speed m G) := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  apply mfold_right_angle_patch_of_sector_solution hm g.cont g.zero g.pos g.corner
    (speed_range hm1 g.cont g.pos)
  · intro d hd
    exact (mul_eq_zero.mp ((reduction hm1 g.cont g.zero g.pos d (g.pos d hd.1 hd.2).le).trans
      (hz d hd))).resolve_left (by positivity)
  · intro d hd h
    apply ht d hd
    rw [(vertical hm1 g d (g.pos d hd.1 hd.2)).deriv,h,mul_zero]

theorem speed_gt_quarter (hm : 1 ≤ m) (g : Profile G) {M : ℝ}
    (hM : (2/(m:ℝ))*M < Real.log 2) (hc : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ M) :
    1/4 < speed m G := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hw : 1/2 < weight m M := by
    rw [weight,neg_mul,Real.exp_neg,one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr
      ((Real.lt_log_iff_exp_lt (by norm_num)).mp hM)
  have h := (flux_bounds hm g.cont.measurable g.pos hc).2
  have hu : flux m G < (m:ℝ)/4 := by
    refine h.trans_lt ?_
    rw [height,div_lt_iff₀ (by positivity),show (m:ℝ)/4*(2/m) = 1/2 by field_simp; ring]
    linarith
  have hd : flux m G / m < 1/4 := (div_lt_iff₀ hm0).mpr (by linarith)
  unfold speed
  linarith

theorem large_speed (hm : 12 ≤ m) (g : Profile G)
    (hc : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ 4) : 1/4 < speed m G :=
  speed_gt_quarter (by omega) g (m12_up_bM_lt_log_two hm).2 hc

theorem band_speed (hm : 5 ≤ m) (g : Profile G)
    (hc : ∀ s ∈ Ioc (0:ℝ) Real.pi, G s ≤ 8/5) : 1/4 < speed m G := by
  have hm5 : (5:ℝ) ≤ m := by exact_mod_cast hm
  apply speed_gt_quarter (by omega) g _ hc
  apply lt_of_le_of_lt _ two_thirds_lt_log_two
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < (m:ℝ))]
  linarith

#print axioms strict
#print axioms weak
#print axioms large_speed
#print axioms band_speed
end
end VortexM2.Sector
