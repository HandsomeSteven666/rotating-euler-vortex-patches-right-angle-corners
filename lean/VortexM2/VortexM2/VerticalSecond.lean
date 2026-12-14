import VortexM2.VerticalProduct

open Set MeasureTheory Filter
namespace VortexM2.Vertical
open Source Band Sector
noncomputable section
variable {m : ℕ} {M κ d s r t y x : ℝ} {G : ℝ → ℝ}

theorem early (hm : 1 ≤ m) (hd : d ∈ Ioc 0 Real.pi) (h : Cut G d t)
    (hd' : Real.pi/2 ≤ d) (hr : cutHeight G y ∈ Icc 0 Real.pi)
    (ht : 0 < t) (hy : 0 < y) (hy' : y ≤ t/2) :
    horiz G (splice m d t) y ≤ horiz G (signal m d t (q m t)) y := by
  have hv : y < t := by linarith
  have hj := cap_mass hr ⟨hd',hd.2⟩ (below hd h hv) (sub_pos.mpr hv)
  have hx := upper_change hr hy (show y ≤ t-y by linarith)
    (fun _ hz => zero_le hr (hy.trans_le hz.1))
  have hm' := maximum hr ⟨hd.1.le,hd.2⟩ (sub_pos.mpr hv)
  have hq := qp hm ht
  have hw := wpos m y
  unfold horiz
  simp only [splice,if_pos hy']
  rw [intervalIntegral.integral_const,smul_eq_mul,signal_section m _ _ _ hv.ne' hy]
  unfold first
  unfold width at *
  linarith only [mul_le_mul_of_nonneg_left hj hw.le,
    mul_le_mul_of_nonneg_left hx (mul_pos hw hq).le,
    mul_le_mul_of_nonneg_left hm' (mul_pos hw hq).le]

theorem adjust (m : ℕ) (r d : ℝ) (hy : 0 < y) (hy' : t/2 < y) (hne : t ≠ y) :
    (∫ s in r..Real.pi, splice m d t (s,y)) =
      (∫ s in r..Real.pi, signal m d t (q m t) (s,y)) -
      weight m y*q m t*(F r 0 y - F r d y) -
      (if y ≤ t then K m t (t-y) else 0)*(J r d (t-y) - width r) := by
  let k := if y ≤ t then K m t (t-y) else 0
  have he (s : ℝ) : splice m d t (s,y) = signal m d t (q m t) (s,y) -
      weight m y*q m t*(logs 0 y s - logs d y s) - k*(pair d (t-y) s-2) := by
    by_cases hh : y ≤ t <;>
      simp only [splice,if_neg hy'.not_le,hh,if_true,if_false,signal,kernel,W_eq,gain,logV,P,
        debit,mid,last,k] <;> ring
  have hp := pc d (sub_ne_zero.mpr hne)
  have hw := kernelW_angle_continuous d t y hy hne
  have hi : Continuous (fun s => signal m d t (q m t) (s,y)) :=
    (continuous_const (y := weight m y)).mul ((((continuous_const (y := q m t)).mul hw).add hp).sub
      (continuous_const (y := (2:ℝ))))
  have hl := (lc 0 hy.ne').sub (lc d hy.ne')
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((hi.sub (continuous_const.mul hl)).intervalIntegrable _ _)
    ((continuous_const.mul (hp.sub continuous_const)).intervalIntegrable _ _),
    intervalIntegral.integral_sub (hi.intervalIntegrable _ _)
      ((continuous_const.mul hl).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul (weight m y*q m t),
    intervalIntegral.integral_const_mul k,
    intervalIntegral.integral_sub ((lc 0 hy.ne').intervalIntegrable _ _)
      ((lc d hy.ne').intervalIntegrable _ _),
    intervalIntegral.integral_sub (hp.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,smul_eq_mul]
  unfold F J width k
  ring

theorem far_half (hm : 1 ≤ m) (hd : d ∈ Ioc 0 Real.pi) (h : Cut G d t)
    (hd' : Real.pi/2 ≤ d) (ht : 0 < t) (hg : Monotone G) (hc : Cap G M κ)
    (hp : ∀ s ∈ Ioc 0 Real.pi, 0 < G s) (hz : H m G d t = 0) :
    0 < boundary m G d t := by
  have hd0 : d ∈ Icc 0 Real.pi := ⟨hd.1.le,hd.2⟩
  have ha := splice_pos hm ht hd0 hg hc hp
  have hb := at_root hm hd0 ht hg.measurable hc hz (q m t)
  rw [qheight hm ht,sub_self,zero_mul,add_zero] at hb
  rw [← hb]
  refine mul_pos (by positivity) (ha.trans_le ?_)
  obtain ⟨hi,he⟩ := horizontal hg (splice_int m M t hd0)
  obtain ⟨hi',he'⟩ := horizontal hg (signal_int m M t (q m t) hd0)
  rw [he,he']
  apply integral_mono_ae hi hi'
  have hn : ∀ᵐ y ∂heightMeasure M, y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 M)
    measurableSet_Ioc] with y hy hy'
  have hr := (layer_cut m hg t y).1
  rcases le_or_gt y (t/2) with h1|h1
  · exact early hm hd h hd' hr ht hy'.1 h1
  unfold horiz
  rw [adjust m _ _ hy'.1 h1 hy.symm]
  apply le_trans (sub_le_self _ _) (sub_le_self _ (mul_nonneg
    (mul_pos (wpos m y) (qp hm ht)).le (sub_nonneg.mpr (maximum hr hd0 hy'.1))))
  rcases lt_or_gt_of_ne hy with hh|hh
  · rw [if_pos hh.le]
    exact mul_nonneg (Kbounds hm ht ⟨h1.le,hh.le⟩).1 (sub_nonneg.mpr
      (cap_mass hr ⟨hd',hd.2⟩ (below hd h hh) (sub_pos.mpr hh)))
  rw [if_neg hh.not_le,zero_mul]
#print axioms far_half

end
end VortexM2.Vertical
