import VortexM2.TracePrefix
import VortexM2.M2SliceClosure

open Set MeasureTheory
namespace VortexM2.Prefix
open Slice FiniteCert
noncomputable section

abbrev old := clampedCandidate oldCoefficients
def tol : ℝ := 1/10^40

theorem wide_hat (x : PhaseInterval) (hx : 1/15 ≤ hatCoord x) : Wide x := by
  have hd : 0 < (x:ℝ) := by
    rcases x.2.1.eq_or_lt with h|h
    · rw [← h,hatCoord_zero] at hx; norm_num at hx
    exact h
  obtain ⟨hz,h1⟩ := centerZ_range hd x.2.2
  have he : hatCoord x ≤ Real.sqrt (centerZ x) := by
    have hs := Real.mul_le_sin (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg (centerZ x)))
      (Real.arcsin_le_pi_div_two _)
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (centerZ x)])
      (Real.sqrt_le_one.mpr h1)] at hs
    rw [hatCoord,mul_div_right_comm]
    exact hs
  have hl : 1/225 ≤ centerZ x := by nlinarith [Real.sq_sqrt hz.le]
  have hArg := centerArg_pos hd x.2.2
  have hu : centerArg x ≤ x := by
    unfold centerArg centerA
    apply (div_le_iff₀ Real.pi_pos).mpr
    have ha : (x:ℝ)*(1-x/(2*Real.pi)) ≤ x := mul_le_of_le_one_right hd.le
      (sub_le_self _ (div_nonneg hd.le (by positivity)))
    nlinarith [Real.pi_gt_three]
  rw [centerZ,if_neg hd.ne'] at hz hl
  have hp := inv_pos.mp hz
  rw [← one_div (1-Real.log (centerArg x)),div_le_div_iff₀ (by norm_num) hp] at hl
  refine ⟨le_trans ?_ hu,x.2.2⟩
  rw [← Real.log_le_log_iff floor_pos hArg,floorD,Real.log_zpow]
  push_cast
  linarith [two_thirds_lt_log_two]

theorem knot_first : 1/15 ≤ mesh.knot 1 := by
  have hw : M2.widths.getD 0 0 = 71325378561022510 := by decide +kernel
  change 1/15 ≤ knotOf M2.widths 1
  rw [knotOf,Finset.sum_range_one,hw]
  norm_num

theorem wide_node (i : Fin 128) : Wide (mesh.point i) :=
  wide_hat _ (by rw [mesh.at_point]; exact knot_first.trans (mesh.mono (by omega) (by omega)))

theorem wide_cell {k a v : ℕ} (hk : 0 < k) (hk' : k < 128)
    {x : PhaseInterval} (hx : Within k a v x) : Wide x := by
  have hl : 0 ≤ rel k x := (Nat.cast_nonneg a).trans hx.1
  have hr := sub_pos.mpr (mesh.inc k hk')
  have hu : (0:ℝ) < unit := by norm_num [unit]
  unfold rel at hl
  have hd := nonneg_of_mul_nonneg_left hl hu
  rw [le_div_iff₀ hr,zero_mul] at hd
  have hs := hd
  exact wide_hat _ (knot_first.trans ((mesh.mono hk (by omega)).trans (sub_nonneg.mp hs)))

def Wrow (d s : ℝ) := Real.exp (-old s) * kernelW d (old d) s (old s)
def Krow (v : WeightedBanach) (d s : ℝ) :=
  sourceDirection v s * (Real.exp (-old s)*kernelCorrected d (old d) s (old s))
def reducedB (d : ℝ) := 1/(4*Real.pi) * (∫ s in cutoff..Real.pi, Wrow d s) / (d*endpointWeight d)
def reducedS (v : WeightedBanach) (d : ℝ) :=
  1/(4*Real.pi*d^2*endpointWeight d) * ∫ s in cutoff..Real.pi, Krow v d s

theorem Wcap {d s : ℝ} (hd : Wide d) (hs : s ∈ Ioc 0 cutoff) :
    |Wrow d s| ≤ 1800 - 4*Real.log s := by
  have hu (x : ℝ) (hx : x ∈ Ioc 0 Real.pi) : old x ∈ Icc 0 16 := by
    obtain ⟨ha,_,hc⟩ := oldCenter_wide_cone hx
    exact ⟨ha,hc.trans (by norm_num)⟩
  have hy := hu s ⟨hs.1,hs.2.trans cut_pi.le⟩
  have ht := hu d ⟨floor_pos.trans_le hd.1,hd.2⟩
  rw [Wrow,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr hy.1))).trans (kernels hd hs ht hy).2

theorem Kcap {d s : ℝ} (hd : Wide d) (hs : s ∈ Ioc 0 cutoff) (v : WeightedBanach) :
    |Krow v d s| ≤ ‖v‖ * major s := by
  have hs' : s ∈ Ioc 0 Real.pi := ⟨hs.1,hs.2.trans cut_pi.le⟩
  have ht : 0 ≤ old d := (oldCenter_wide_cone ⟨floor_pos.trans_le hd.1,hd.2⟩).1
  have hu : s * |Real.exp (-old s)*kernelU s (old s)| ≤ 3*Real.pi+2 := by
    simpa only [Sector.weight,Nat.cast_ofNat,div_self (by norm_num : (2:ℝ) ≠ 0),neg_one_mul] using
      Sector.hu (m := 2) hs' (show 0 ≤ old s from (oldCenter_wide_cone hs').1)
  have hc : |2*correctionH (old d)| ≤ 2 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (correctionH_nonneg_of_nonneg ht))]
    unfold correctionH
    linarith [Real.exp_pos (-old d)]
  rw [Krow,abs_mul]
  refine (mul_le_mul_of_nonneg_right (extendedPerturbation_abs_le (weightedBanachEquiv v) hs.1.le)
    (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [kernelCorrected,mul_sub,mul_left_comm (Real.exp _) (2*correctionH (old d))]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hs.1.le).trans ?_
  rw [mul_add,abs_mul (2*correctionH _),mul_left_comm s |2*correctionH _|]
  have h1 := (mul_le_of_le_one_left (abs_nonneg (Wrow d s)) (hs.2.trans cut_small)).trans (Wcap hd hs)
  have h2 := mul_le_mul hc hu (mul_nonneg hs.1.le (abs_nonneg _)) (by norm_num)
  change s * |Wrow d s| + _ ≤ major s
  unfold major
  linarith [Real.log_nonpos hs.1.le (hs.2.trans cut_small),Real.pi_lt_d2]

theorem truncB {d : PhaseInterval} (hd : Wide d) :
    |oldCenter_multiplierMap d - reducedB d| ≤ tol := by
  have hp := floor_pos.trans_le hd.1
  have ht := (oldCenter_wide_cone ⟨hp,hd.2⟩).1
  have hi : IntervalIntegrable (Wrow d) volume 0 Real.pi :=
    weightedBoundary_intervalIntegrable (clampedCandidate_continuous oldCoefficients).measurable d.2 ht
      (fun _ hs => (oldCenter_wide_cone hs).1) (fun _ hs => (oldCenter_wide_cone hs).2.2)
  have he := truncate_estimate zero_le_one hi (fun s hs => (Wcap hd hs).trans
    (by rw [one_mul]; unfold major; linarith [Real.log_nonpos hs.1.le (hs.2.trans cut_small)]))
  have hL : 0 < endpointWeight d := zero_lt_one.trans_le (endpointWeight_ge_one d hp)
  change |continuousNormalizedMultiplier old d - _| ≤ _
  rw [continuousNormalizedMultiplier,if_neg hp.ne']
  change |1/(4*Real.pi) * (∫ s in (0:ℝ)..Real.pi, Wrow d s) / (d*endpointWeight d) - _| ≤ _
  rw [reducedB,← sub_div,← mul_sub,mul_div_right_comm,abs_mul,
    abs_of_pos (by positivity : 0 < (1/(4*Real.pi))/(d*endpointWeight d))]
  exact (mul_le_mul (scale_le hd).1 he (abs_nonneg _) (one_div_nonneg.mpr floor_pos.le)).trans
    (by norm_num [floorD,err,tol])

theorem truncS {d : PhaseInterval} (hd : Wide d) (v : WeightedBanach) :
    |continuousSourceRow old (sourceDirection v) d - reducedS v d| ≤ tol * ‖v‖ := by
  have hp := floor_pos.trans_le hd.1
  have ht := (oldCenter_wide_cone ⟨hp,hd.2⟩).1
  have hi : IntervalIntegrable (Krow v d) volume 0 Real.pi :=
    source_tangent_intervalIntegrable (clampedCandidate_continuous oldCoefficients).measurable
      (extendedPerturbation_continuous (weightedBanachEquiv v)).measurable d.2 ht (norm_nonneg v)
      (fun _ hs => (oldCenter_wide_cone hs).1) (fun _ hs => (oldCenter_wide_cone hs).2.2)
      (fun _ hs => (oldCenter_wide_cone hs).2.1)
      (fun _ hs => extendedPerturbation_abs_le (weightedBanachEquiv v) hs.1.le)
  have he := truncate_estimate (norm_nonneg v) hi (fun _ hs => Kcap hd hs v)
  have hL : 0 < endpointWeight d := zero_lt_one.trans_le (endpointWeight_ge_one d hp)
  rw [continuousSourceRow,if_neg hp.ne']
  change |1/(4*Real.pi*d.val^2*endpointWeight d) * (∫ s in (0:ℝ)..Real.pi, Krow v d s) - _| ≤ _
  rw [reducedS,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 1/(4*Real.pi*d.val^2*endpointWeight d))]
  refine (mul_le_mul (scale_le hd).2 he (abs_nonneg _) (by have := floor_pos; positivity)).trans ?_
  rw [mul_left_comm,mul_comm tol]
  exact mul_le_mul_of_nonneg_left (by norm_num [floorD,err,tol]) (norm_nonneg _)

#print axioms wide_cell
#print axioms wide_node
#print axioms truncB
#print axioms truncS
end
end VortexM2.Prefix
