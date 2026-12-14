import VortexM2.VerticalCompare

open Set MeasureTheory Filter Topology
namespace VortexM2.Vertical
open Band Reflected
noncomputable section
variable {r d v t y : ℝ} {G : ℝ → ℝ}

theorem cap_mass (hr : r ∈ Icc 0 Real.pi) (hd : d ∈ Icc (Real.pi/2) Real.pi)
    (hrd : r ≤ d) (hv : 0 < v) : width r ≤ J r d v := by
  have hm : AntitoneOn (J r d) (Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
      (fun _ hx => (dJ d hr hx).continuousAt.continuousWithinAt)
      (fun _ hx => (dJ d hr (interior_subset hx)).hasDerivWithinAt)
    intro u hu
    have hp : 0 < u := interior_subset hu
    rw [tilt_id d r hp]
    have hc : Real.cos d ≤ 0 := (Real.cos_le_cos_of_nonneg_of_le_pi
      (half_pos Real.pi_pos).le hd.2 hd.1).trans_eq Real.cos_pi_div_two
    have hh := (Real.cos_le_cos_of_nonneg_of_le_pi hr.1 hd.2 hrd)
    have hn : Real.cos d*Real.cosh u ≤ Real.cos r := by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr (Real.one_le_cosh u))]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2))
      (sub_nonpos.mpr hn)) (mul_pos (kernelN_angle_pos hp.ne' _) (kernelN_angle_pos hp.ne' _)).le
  have hlim : Tendsto (fun z : ℝ => width r*(1-2/(Real.exp z+1))) atTop (𝓝 (width r)) := by
    have hz := (tendsto_const_nhds (x := (2:ℝ))).div_atTop
      (tendsto_atTop_add_const_right atTop (1:ℝ) Real.tendsto_exp_atTop)
    simpa only [sub_zero,mul_one] using ((tendsto_const_nhds (x := (1:ℝ))).sub hz).const_mul (width r)
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop v] with z hz
  have h0 := hv.trans_le hz
  apply le_trans _ (hm hv h0 hz)
  have hl (a : ℝ) : 1-2/(Real.exp z+1) ≤ mass z a := by
    have h : 1-2/(Real.exp z+1) = Real.sinh z/(Real.cosh z+1) := by
      rw [Real.sinh_eq,Real.cosh_eq,Real.exp_neg]
      field_simp
      ring
    rw [h]
    exact div_le_div_of_nonneg_left (Real.sinh_nonneg_iff.mpr h0.le)
      (kernelN_angle_pos h0.ne' _) (by unfold kernelN; linarith [Real.neg_one_le_cos a])
  have he := intervalIntegral.integral_mono_on hr.2
    ((continuous_const : Continuous (fun _ : ℝ => 2*(1-2/(Real.exp z+1)))).intervalIntegrable
      (μ := volume) r Real.pi) ((pc d h0.ne').intervalIntegrable _ _)
    (fun s _ => by unfold pair; linarith only [hl (s-d),hl (s+d)])
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  unfold width J
  linarith only [he]

theorem below (hd : d ∈ Ioc 0 Real.pi) (h : Cut G d t) (hy : y < t) :
    cutHeight G y ≤ d := by
  let S := insert Real.pi {s : ℝ | s ∈ Ioc 0 Real.pi ∧ y ≤ G s}
  have h0 : 0 ∈ lowerBounds S := by
    rintro _ (rfl|hx)
    · exact Real.pi_pos.le
    exact hx.1.1.le
  have hp : cutHeight G y ≤ Real.pi := csInf_le ⟨0,h0⟩ (mem_insert _ _)
  by_contra! he
  obtain ⟨x,hdx,hx⟩ := exists_between he
  have hs : x ∈ Ioc 0 Real.pi := ⟨hd.1.trans hdx,hx.le.trans hp⟩
  exact hx.not_le (csInf_le ⟨0,h0⟩ (mem_insert_of_mem _
    (show x ∈ {s : ℝ | s ∈ Ioc 0 Real.pi ∧ y ≤ G s} from ⟨hs,hy.le.trans (h.2 x hs hdx)⟩)))

theorem above (hd : d ∈ Ioc 0 Real.pi) (h : Cut G d t) (hy : t < y) :
    d ≤ cutHeight G y := by
  apply le_csInf ⟨_,mem_insert _ _⟩
  rintro x (rfl|hx)
  · exact hd.2
  exact le_of_not_gt (fun hxd => hy.not_le (le_trans hx.2 (h.1 x hx.1 hxd)))

theorem signed (hd : d ∈ Ioc 0 Real.pi) (h : Cut G d t)
    (hd' : d ≤ Real.pi/2) (hr : cutHeight G y ∈ Icc 0 Real.pi)
    (ht : 0 < t) (hy : 0 < y) (hne : t ≠ y) :
    (if y ≤ t then 2*Real.pi*y else 0) ≤
      F (cutHeight G y) 0 y - F (cutHeight G y) d (t-y) + t*J (cutHeight G y) d (t-y) := by
  let r := cutHeight G y
  have hd0 : d ∈ Icc 0 Real.pi := ⟨hd.1.le,hd.2⟩
  rcases lt_or_gt_of_ne hne with hty|hyt
  · rw [if_neg hty.not_le]
    have h0 := sub_pos.mpr hty
    have hm := increasing hr ⟨hd.1.le,hd'⟩ (above hd h hty)
    have he := lower_change hr h0 (sub_le_self y ht.le)
      (fun v hv => hm h0 (h0.trans_le hv.1) hv.1)
    have hf : F r d (t-y) = F r d (y-t) := by
      unfold F
      rw [← neg_sub]
      simp_rw [logs_even]
    have hj : J r d (t-y) = -J r d (y-t) := by
      unfold J
      rw [← neg_sub]
      simp_rw [pair_odd]
      rw [intervalIntegral.integral_neg]
    change 0 ≤ F r 0 y - F r d (t-y) + t*J r d (t-y)
    rw [hf,hj]
    linarith only [he,maximum hr hd0 hy]
  rw [if_pos hyt.le]
  have hv := sub_pos.mpr hyt
  have hrd : r ∈ Icc 0 d := ⟨hr.1,below hd h hyt⟩
  have hπ := above_half hrd hd' hv
  rcases le_total y (t-y) with hle|hle
  · have hu := upper_change hr hy hle (D := J r d (t-y)) (by
      intro z hz
      apply le_trans _ (angleJ hr hd0 hv)
      have hp := hy.trans_le hz.1
      rw [zeroJ r hp,zeroJ r hv]
      exact mul_le_mul_of_nonneg_left (mass_mono hr hp hz.2) (by norm_num))
    linarith only [hu,maximum hr hd0 hv,mul_le_mul_of_nonneg_right hπ hy.le]
  have hl := lower_change (d := d) hr hv hle
    (fun _ hu => above_half hrd hd' (hv.trans_le hu.1))
  linarith only [hl,maximum hr hd0 hy,mul_le_mul_of_nonneg_right hπ ht.le]

#print axioms signed
end
end VortexM2.Vertical
