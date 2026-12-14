import VortexM2.MfoldDirectional
import VortexM2.EndpointResidual

/-! Reuse the same near and far envelopes for every 0 < 2/m ≤ 1.
The correction cancels exactly out of the third-order Taylor remainder. -/
open Set MeasureTheory Filter Topology
namespace VortexM2.Sector
noncomputable section
variable {m : ℕ} {G : ℝ → ℝ}

theorem height_gap (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - height m t ∧ t - height m t ≤ t^2/2 := by
  let b := 2/(m:ℝ)
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hb : 0 < b := div_pos (by norm_num) (by linarith)
  have hb' : b ≤ 1 := (div_le_one (by linarith : 0 < (m:ℝ))).mpr hm2
  have h : t - height m t = (b*t-correctionH (b*t))/b := by
    change t - (1-Real.exp (-b*t))/b = _
    rw [neg_mul,correctionH]
    field_simp
    ring
  rw [h]
  refine ⟨div_nonneg (sub_nonneg.mpr (correctionH_le_height _)) hb.le,?_⟩
  rw [div_le_iff₀ hb]
  refine (height_minus_correction_le_quad (mul_nonneg hb.le ht)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hb.le hb') (sq_nonneg t)]

theorem u_small {s y : ℝ} (hs : 0 < s) (hπ : s ≤ Real.pi) (hy : 0 ≤ y) :
    weight m y * kernelU s y ≤ 1+Real.pi^2*5/(2*s) := by
  have hu' := (mul_le_mul_of_nonneg_left (le_abs_self _) hs.le).trans (hu (m := m) ⟨hs,hπ⟩ hy)
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_three]

theorem far_K (hm : 2 ≤ m) {s d t y : ℝ} (hs : 0 < s) (hsπ : s ≤ Real.pi)
    (hd : 0 ≤ d) (hfar : 4*d ≤ s) (ht0 : 0 ≤ t) (ht : t ≤ 2*d)
    (hy0 : 0 ≤ y) (hy : y ≤ 5*s) :
    |weight m y*Sector.K m d t s y| ≤ farWeightedEnvelope s d t := by
  let K := Sector.K m d t s y
  let A := (d^2-t^2)*kernelUy s y
  let B := 2*(t-height m t)*kernelU s y
  let e := weight m y
  have hR : |K-A-B| ≤ farTaylorConstant*(d^3/s^3) :=
    by
      have h := far_centered_remainder_uniform hs hsπ hd hfar ht0 ht hy0 hy
      convert h using 2
      unfold K A B Sector.K kernelCorrected
      ring
  have hU := u_small (m := m) hs hsπ hy0
  have hU0 : 0 ≤ kernelU s y := by
    have hN := (show 0 < 2/Real.pi^2*s^2 by positivity).trans_le
      (kernelN_angular_minorant (y := y) (by simpa [abs_of_pos hs] using hsπ))
    unfold kernelU
    exact add_nonneg zero_le_one (div_nonneg (Real.sinh_nonneg_iff.mpr hy0) hN.le)
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := weight_le m hy0
  have hA : e*|A| ≤ |d^2-t^2| * kernelUyCap/s^2 := by
    have hA' := kernelUy_cone_upper hs hsπ hy0 hy
    dsimp only [A]
    rw [abs_mul, mul_div_assoc]
    exact ((mul_le_of_le_one_left (by positivity : 0 ≤ |d^2-t^2| * |kernelUy s y|) he1).trans
      (mul_le_mul_of_nonneg_left hA' (abs_nonneg _)))
  have hB : e*|B| ≤ 4*d^2*(1+Real.pi^2*5/(2*s)) := by
    have hgap0 : 0 ≤ t-height m t := (height_gap hm ht0).1
    have hgap := (height_gap hm ht0).2
    have hsq := pow_le_pow_left₀ ht0 ht 2
    have hh : 2*(t-height m t) ≤ 4*d^2 := by nlinarith
    dsimp only [B]
    simp only [abs_mul, abs_of_nonneg hgap0, abs_of_nonneg hU0,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    rw [show e*(2*(t-height m t)*kernelU s y) =
      (2*(t-height m t))*(e*kernelU s y) by ring]
    exact mul_le_mul hh hU (mul_nonneg he0 hU0) (by positivity)
  have her : e*|K-A-B| ≤ farTaylorConstant*(d^3/s^3) :=
    (mul_le_of_le_one_left (abs_nonneg _) he1).trans hR
  have ht' := (abs_add_le (K-A-B+A) B).trans (add_le_add_right (abs_add_le (K-A-B) A) _)
  rw [show K-A-B+A+B=K by ring] at ht'
  rw [abs_mul, abs_of_pos (show 0 < weight m y from Real.exp_pos _)]
  change e*|K| ≤ _
  have htr := mul_le_mul_of_nonneg_left ht' he0
  rw [mul_add, mul_add] at htr
  unfold farWeightedEnvelope
  linarith only [htr,hA,hB,her]

theorem near_K (hm : 2 ≤ m) {s d t y : ℝ} (hd : 0 < d) (hdπ : 5*d ≤ Real.pi)
    (ht0 : 0 ≤ t) (ht : t ≤ 2*d) (hs : 0 < s) (hnear : s ≤ 4*d)
    (hmiss : s ≠ d) (hy0 : 0 ≤ y) (hy : y ≤ 5*s) :
    (5*s)*|weight m y*K m d t s y| ≤ 20*d*nearWEnvelope (s/d)+4*d*nearAngularCap := by
  have hsπ : s ≤ Real.pi := by linarith
  have hW := near_kernelW_uniform hd hdπ ht0 ht hs hnear hmiss hy0 hy
  have hw' : |weight m y * kernelW d t s y| ≤ nearWEnvelope (s/d) := by
    rw [abs_mul,abs_of_pos (show 0 < weight m y from Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le m hy0)).trans hW
  have hu' : (5*s) * |weight m y * kernelU s y| ≤ nearAngularCap := by
    unfold nearAngularCap
    nlinarith [hu (m := m) ⟨hs,hsπ⟩ hy0,Real.pi_gt_three]
  have hh : |2*height m t| ≤ 4*d := by
    have hh0 : 0 ≤ height m t := div_nonneg (sub_nonneg.mpr (weight_le m ht0)) (by positivity)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*height m t)]
    linarith [(height_gap hm ht0).1]
  rw [K,mul_sub,mul_left_comm (weight m y) (2*height m t)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : 0 ≤ 5*s)).trans ?_
  rw [mul_add,abs_mul (2*height m t),mul_left_comm (5*s) |2*height m t|]
  exact add_le_add (mul_le_mul (by linarith) hw' (abs_nonneg _) (by positivity))
    (mul_le_mul hh hu' (by positivity) (by positivity))

set_option maxHeartbeats 500000 in
theorem H_endpoint (hm : 2 ≤ m) (hG : Measurable G) {Y d t : ℝ} (hc : Cap G Y 5)
    (hd : 0 < d) (hdπ : 5*d ≤ Real.pi) (ht0 : 0 ≤ t) (ht : t ≤ 2*d) :
    |H m G d t| ≤ (1/(4*Real.pi))*
      ((5*kernelUyCap)*|d^2-t^2| * Real.log (Real.pi/(4*d))+endpointResidualConstant*d^2) := by
  have hm1 : 1 ≤ m := by omega
  let J := fun s => inner m d s (G s) t
  have h4 : 4*d ≤ Real.pi := by linarith
  have hD : d ∈ Icc 0 Real.pi := ⟨hd.le,by linarith⟩
  have hi : IntegrableOn J (Ioc (0:ℝ) Real.pi) volume := inner_int hm1 hD ht0 hG hc
  have hi1 : IntervalIntegrable J volume 0 (4*d) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0:ℝ)≤4*d)]
    exact hi.mono_set (Ioc_subset_Ioc_right h4)
  have hi2 : IntervalIntegrable J volume (4*d) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h4]
    exact hi.mono_set (Ioc_subset_Ioc_left (by positivity))
  have hn := near_integral_from_envelope hd hi1 (by
    intro s hs hsd
    obtain ⟨h0,_,h5⟩ := hc s ⟨hs.1,hs.2.trans h4⟩
    let A := 20*d*nearWEnvelope (s/d)+4*d*nearAngularCap
    have ha : 0 ≤ A := by
      have := nearWEnvelope_nonneg (s/d)
      unfold A nearAngularCap
      positivity
    have hp : 0 < 5*s := mul_pos (by norm_num) hs.1
    have hh := integrated (s := 5*s) (κ := 1) h0 (by linarith) hp
      (fun y => weight m y*K m d t s y) ha (fun y hy =>
        near_K hm hd hdπ ht0 ht hs.1 hs.2 hsd hy.1.le (hy.2.trans h5))
    rw [one_mul,Real.norm_eq_abs] at hh
    exact hh)
  have hf := far_integral_from_envelope hd h4 hi2 (by
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    obtain ⟨h0,_,h5⟩ := hc s ⟨hs0,hs.2⟩
    have hh := integrated (s := 1) (κ := 5*s) h0 (by linarith) zero_lt_one
      (fun y => weight m y*K m d t s y) (farWeightedEnvelope_nonneg hs0 hd.le)
      (fun y hy => by rw [one_mul]; exact far_K hm hs0 hs.2 hd.le hs.1.le ht0 ht hy.1.le (hy.2.trans h5))
    exact hh)
  rw [H_eq hm1 hD ht0 hG hc]
  change |(1/(4*Real.pi))*(∫ s in Ioc 0 Real.pi, J s)| ≤ _
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,abs_mul,abs_of_nonneg (by positivity : 0≤1/(4*Real.pi))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add hn hf).trans_eq ?_)
  unfold endpointResidualConstant
  ring

#print axioms H_endpoint
end
end VortexM2.Sector
