import VortexM2.MfoldPolarIntegral
import VortexM2.StreamOrbitIdentity

/-! The strip potential and its exact normalization for every positive multiplicity. -/
open Set MeasureTheory
namespace VortexM2.Sector
noncomputable section

def weight (m : ℕ) (y : ℝ) := Real.exp (-(2/(m:ℝ))*y)
def height (m : ℕ) (t : ℝ) := (1 - weight m t)/(2/(m:ℝ))
def flux (m : ℕ) (G : ℝ → ℝ) :=
  (1/(2*Real.pi)) * ∫ s in (0:ℝ)..Real.pi, ∫ y in (0:ℝ)..G s, weight m y * kernelU s y
def potential (m : ℕ) (G : ℝ → ℝ) (d t : ℝ) :=
  (1/(4*Real.pi)) * ∫ s in (0:ℝ)..Real.pi, ∫ y in (0:ℝ)..G s, weight m y * kernelW d t s y
def H (m : ℕ) (G : ℝ → ℝ) (d t : ℝ) := potential m G d t - height m t * flux m G
def speed (m : ℕ) (G : ℝ → ℝ) := 1/2 - flux m G / m

variable {m : ℕ} {G : ℝ → ℝ}

theorem point_pow (hm : 1 ≤ m) (d t : ℝ) :
    mfoldPolarPoint m d t ^ m = expPolar t d := by
  have h : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [mfoldPolarPoint,expPolar,mul_pow,polarUnit_pow_nat,← Complex.ofReal_pow,← Real.exp_nat_mul,
    show (m:ℝ) * -(t/m) = -t by field_simp; ring,show (m:ℝ)*(d/m) = d by field_simp]

theorem orbit_point (hm : 1 ≤ m) (d t s y : ℝ) (hy : 0 < y) (hty : t ≠ y) :
    orbit m (mfoldPolarPoint m d t) (mfoldPolarPoint m s y) = kernelW d t s y/2 := by
  have hc : Complex.conjLIE (mfoldPolarPoint m s y) = mfoldPolarPoint m (-s) y := by
    simp only [mfoldPolarPoint,neg_div,polarUnit_neg,Complex.conjLIE_apply,map_mul,Complex.conj_ofReal]
  have he := stream_paired_kernel_m2 d t s y hy hty
  rw [expPolar_zero_zero] at he
  simp only [orbit,pair,one_pow,hc,point_pow hm]
  linarith

theorem polar_orbit (hm : 1 ≤ m) (hG : Continuous G)
    (hg : ∀ s ∈ Icc (0:ℝ) Real.pi, 0 ≤ G s) (d t : ℝ) :
    (∫ w in missing m G, orbit m (mfoldPolarPoint m d t) w) =
      (1/(m:ℝ)) * ∫ s in (0:ℝ)..Real.pi, ∫ y in (0:ℝ)..G s, weight m y * kernelW d t s y := by
  let z := mfoldPolarPoint m d t
  let g := (missing m G).indicator (orbit m z)
  have hS := missing_measurable hm hG
  have hgm : Measurable g := by
    apply Measurable.indicator _ hS
    unfold orbit pair
    fun_prop
  have hgi : Integrable g := (integrable_indicator_iff hS).2 (orbit_integral hm hG z).1
  have hc (w : ℂ) : g (Complex.conjLIE w) = g w := by
    unfold g
    by_cases h : w ∈ missing m G
    · rw [indicator_of_mem ((missing_conj m G w).2 h),indicator_of_mem h]
      simp only [orbit,pair,Complex.conjLIE_apply,starRingEnd_self_apply]
      ring
    · rw [indicator_of_not_mem (fun u => h ((missing_conj m G w).1 u)),indicator_of_not_mem h]
  have hr (a : ℂ) (ha : a ^ m = 1) (w : ℂ) : g (a*w) = g w := by
    unfold g
    by_cases h : w ∈ missing m G
    · rw [indicator_of_mem ((missing_rot hm G ha w).2 h),indicator_of_mem h]
      have he : (Complex.conjLIE (a*w))^m = (Complex.conjLIE w)^m := by
        simp only [Complex.conjLIE_apply,← map_pow,mul_pow,ha,one_mul]
      simp only [orbit,pair,he,mul_pow,ha,one_mul]
    · rw [indicator_of_not_mem (fun u => h ((missing_rot hm G ha w).1 u)),indicator_of_not_mem h]
  have hp := polar_reduce hm hgm hgi hr hc
  unfold g at hp
  rw [integral_indicator hS] at hp
  rw [hp,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le Real.pi_pos.le] at hs
  dsimp only
  rw [sector_ray hm G (orbit m z) hs (hg s hs),mul_left_comm]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae'
  · have hne : ∀ᵐ y : ℝ, y ≠ t := by rw [ae_iff]; simp
    filter_upwards [hne] with y hy hmem
    simp only [z,weight,orbit_point hm d t s y hmem.1 hy.symm]
    ring
  · exact ae_of_all _ (fun _ h => by exfalso; linarith [h.1,h.2,hg s hs])

theorem potential_identity (hm : 1 ≤ m) (hG : Continuous G)
    (hg : ∀ s ∈ Icc (0:ℝ) Real.pi, 0 ≤ G s) (d t : ℝ) :
    (m:ℝ)^2 * (patchStream (missing m G) 1 -
      patchStream (missing m G) (mfoldPolarPoint m d t)) = potential m G d t := by
  have h := (orbit_integral hm hG (mfoldPolarPoint m d t)).2.symm.trans
    (polar_orbit hm hG hg d t)
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold patchStream potential
  field_simp [hm0,Real.pi_ne_zero] at h ⊢
  rw [← h]
  ring

theorem nonneg_of_profile (h0 : G 0 = 0) (hp : ∀ t, 0 < t → t ≤ Real.pi → 0 < G t) :
    ∀ s ∈ Icc (0:ℝ) Real.pi, 0 ≤ G s := by
  intro s hs
  rcases hs.1.eq_or_lt with h|h
  · rw [← h,h0]
  · exact (hp s h hs.2).le

/-- Equation (P-to-Hb). The pointwise identity holds also off the graph. -/
theorem reduction (hm : 1 ≤ m) (hG : Continuous G) (h0 : G 0 = 0)
    (hp : ∀ s, 0 < s → s ≤ Real.pi → 0 < G s) (d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (m:ℝ)^2 * mfoldPolarStream m G (speed m G) (d,t) = H m G d t := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  let z := mfoldPolarPoint m d t
  let B := Metric.ball (0:ℂ) 1
  let D := patchM m G
  have hz : ‖z‖ = Real.exp (-(t/m)) := norm_expPolar _ _
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ (Real.exp_pos _).ne')
  have hz1 : ‖z‖ ≤ 1 := by
    rw [hz,← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (div_nonneg ht hm0.le))
  have hn : ‖z‖^2 = weight m t := by
    rw [hz,pow_two,← Real.exp_add,weight]
    congr 1
    ring
  have hB : patchStream B z = (weight m t - 1)/4 := by
    unfold patchStream B
    rw [disk_log_potential z hz0 hz1,hn]
    field_simp [Real.pi_ne_zero]
  have hB1 : patchStream B 1 = 0 := by
    unfold patchStream B
    rw [disk_log_potential 1 one_ne_zero (by simp)]
    simp
  have hD := (patchM_isOpen hm hG).measurableSet
  have hsub := patchM_subset_unit_ball hm h0 hp
  have hV := potential_identity hm hG (nonneg_of_profile h0 hp) d t
  change (m:ℝ)^2 * (patchStream (B \ D) 1 - patchStream (B \ D) z) = _ at hV
  change (m:ℝ)^2 * ((patchStream D z - speed m G / 2 * ‖z‖^2) -
    (patchStream D 1 - speed m G / 2 * ‖(1:ℂ)‖^2)) = _
  rw [patchStream_disk_split hD hsub z,patchStream_disk_split hD hsub 1,hB,hB1,hn,
    norm_one,one_pow,H,← hV]
  unfold speed height
  field_simp
  ring

#print axioms reduction
end
end VortexM2.Sector
