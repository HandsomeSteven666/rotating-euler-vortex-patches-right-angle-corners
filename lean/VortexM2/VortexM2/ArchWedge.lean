import VortexM2.WedgeComplete

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

open Vertical

theorem mass_floor (hm : 1 ≤ m) (hbM : 2/(m:ℝ)*M ≤ 6/5) (hy : y ≤ M) : 1/4 ≤ weight m y := by
  have h : 2/(m:ℝ)*y ≤ 6/5 := (mul_le_mul_of_nonneg_left hy
    (Vertical.rate_pos (by omega : 1 ≤ m)).le).trans hbM
  have hh : Real.exp (2/(m:ℝ)*y) ≤ 4 := by
    refine (Real.exp_le_exp.mpr (show 2/(m:ℝ)*y ≤ Real.log 2+Real.log 2 by
      linarith only [h,two_thirds_lt_log_two])).trans ?_
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [weight,neg_mul,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) hh

theorem low_layer (hm : 1 ≤ m) (hbM : 2/(m:ℝ)*M ≤ 6/5) (hd : d ∈ Ioc 0 Real.pi)
    (ht : t = small*Barrier.curve d) (hg : Monotone G) (hc : ∀ s ∈ Ioc 0 Real.pi, G s ≤ Wedge.K*s)
    (hb : t/2 ≤ G (d/2)) (h : Cut G d t)
    (hy : y ∈ Ioc 0 M) (hne : y ≠ t) : bottom t y ≤ layerNet m G d t y := by
  obtain ⟨ht0,ht1,htd⟩ := small_angle hd ht
  have hr := (layer_cut m hg t y).1
  have hw := wpos m y
  unfold layerNet bottom clip
  rcases lt_or_gt_of_ne hne with hh|hh
  · rw [indicator_of_mem (show y ∈ Ioc 0 t from ⟨hy.1,hh.le⟩)]
    have hl := (front hr hy.1 hh).2
    have hu : weight m y * loss (cutHeight G y) t y ≤ 16*t :=
      (mul_le_mul_of_nonneg_left hl hw.le).trans
      (by linarith only [mul_le_mul_of_nonneg_right (weight_le m hy.1.le) (show 0 ≤ 4*Real.pi*t by positivity),mul_le_mul_of_nonneg_right pi4.le ht0.le])
    rw [net,abs_of_pos (sub_pos.mpr hh),mul_sub]
    rcases le_or_gt y (t/2) with hy'|hy'
    · have hx : y ∈ Ioc 0 (t/2) := ⟨hy.1,hy'⟩
      obtain ⟨h1,h2⟩ := cut_small hd ht1 hx hc hb
      have ha := gain_low hd ⟨hr.1,h1⟩ ht0 ht1 htd hx h2
      rw [indicator_of_mem hx]
      linarith only [hu,mul_le_mul (mass_floor hm hbM hy.2) ha
        (show 0 ≤ 1000*y by linarith [hy.1]) hw.le]
    rw [indicator_of_not_mem (show y ∉ Ioc 0 (t/2) from fun h => hy'.not_le h.2)]
    exact sub_le_sub (mul_nonneg hw.le (sub_nonneg.mpr
      (maximum hr ⟨hd.1.le,hd.2⟩ (sub_pos.mpr hh)))) hu
  rw [indicator_of_not_mem (show y ∉ Ioc 0 (t/2) from fun h => by linarith [h.2]),
    indicator_of_not_mem (show y ∉ Ioc 0 t from fun h => hh.not_le h.2),sub_zero]
  exact mul_nonneg hw.le (deep_left hr hd ht0 htd hh (above hd h hh))

theorem low (hm : 1 ≤ m) (hbM : 2/(m:ℝ)*M ≤ 6/5) (hd : d ∈ Ioc 0 Real.pi)
    (ht : t = small*Barrier.curve d) (hg : Monotone G) (hc : Cap G M Wedge.K)
    (hb : t/2 ≤ G (d/2)) (h : G d = t) (hf : 0 ≤ flux m G) : 0 < H m G d t := by
  have hm1 : 1 ≤ m := by omega
  have ht0 := (small_angle hd ht).1
  have ht' : t ∈ Ioc 0 M := ⟨ht0,h.ge.trans (hc d hd).2.1⟩
  obtain ⟨hi,he⟩ := Wedge.balance hd hg hc m t
  obtain ⟨hj,hj'⟩ := bottom_pos ht'
  have hp := hj'.trans_le (integral_mono_ae hj hi (by
    have hn : ∀ᵐ y ∂heightMeasure M, y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 M) measurableSet_Ioc] with y hy hy'
    apply low_layer hm hbM hd ht hg (fun s hs => (hc s hs).2.2) hb _ hy' hy
    rw [← h]; exact at_cut hg d))
  have hn : 0 ≤ t-height m t := by
    rw [height,weight,neg_mul]
    exact (hb_linear_gap_bounds (rate_pos hm1) ht0).1
  rw [he] at hp
  exact (mul_nonneg hn hf).trans_lt (sub_pos.mp (pos_of_mul_pos_right hp (by positivity)))

theorem budget (hm : 1 ≤ m) (hbM : 2/(m:ℝ)*M ≤ 6/5) (ht : t ∈ Ioc 0 M) : t^2/8 ≤ total m t := by
  have hi : (∫ y in (0:ℝ)..t, (1/4)*(t-y)) ≤ total m t := by
    apply intervalIntegral.integral_mono_on ht.1.le
      ((continuous_const.mul (continuous_const.sub continuous_id')).intervalIntegrable _ _)
      ((wc m t).intervalIntegrable _ _)
    intro y hy
    exact (mul_le_mul_of_nonneg_right (mass_floor hm hbM (hy.2.trans ht.2))
      (sub_nonneg.mpr hy.2)).trans_eq (mul_sub _ _ _)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,integral_id] at hi
  linarith only [hi]

theorem high (hm : 1 ≤ m) (hm6 : M ≤ 6) (hbM : 2/(m:ℝ)*M ≤ 6/5) (hd : d ∈ Ioc 0 Real.pi) (hd' : 1000000*d ≤ t)
    (ht : t ∈ Ioc 0 M) (hg : Monotone G) (hc : Cap G M k)
    (h : G d = t) (hf : flux m G ≤ height m M) : H m G d t < 0 := by
  have hm' : 1 ≤ m := by omega
  have hu : Cap G 12 k := fun s hs => ⟨(hc s hs).1,
    (hc s hs).2.1.trans (by linarith),(hc s hs).2.2⟩
  obtain ⟨hi,he⟩ := Wedge.balance hd hg hu m t
  obtain ⟨hj,hj'⟩ := integrated m (show t ∈ Ioc 0 6 from ⟨ht.1,ht.2.trans hm6⟩)
  have hz : Cut G d t := by rw [← h]; exact at_cut hg d
  have hh := le_trans (integral_mono_ae hi hj (by
    have hn : ∀ᵐ y ∂heightMeasure 12, y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 12) measurableSet_Ioc] with y hy hy'
    exact Wedge.top_bound m hd hd' (ht.2.trans hm6) hg hz hy' hy)) hj'
  rw [he,← total_id hm' ht.1] at hh
  have hh' : (2/m)*flux m G ≤ 3/4 := by
    have hb := Vertical.rate_pos hm'
    have hf' := mul_le_mul_of_nonneg_left hf hb.le
    rw [height,mul_div_cancel₀ _ hb.ne'] at hf'
    linarith only [hf',mass_floor hm hbM (le_refl M)]
  have hv := budget hm hbM ht
  have hp := sq_pos_of_pos ht.1
  have hx : 0 < total m t := by linarith
  have h1 := mul_le_mul_of_nonneg_right hh' (mul_pos Real.pi_pos hx).le
  have h2 := mul_lt_mul_of_pos_right Real.pi_gt_three hx
  apply neg_of_mul_neg_right _ (show 0 ≤ 4*Real.pi by positivity)
  linarith only [hh,hv,hp,h1,h2]

#print axioms low
#print axioms high

end
end VortexM2.Arch
