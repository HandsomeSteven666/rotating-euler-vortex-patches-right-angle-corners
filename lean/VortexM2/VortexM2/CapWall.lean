import VortexM2.CapPrefix

open Set MeasureTheory Filter
namespace VortexM2.Barrier
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t s x y A H₀ : ℝ} {G L U : ℝ → ℝ}
theorem test_le (hm : 9 ≤ m) (d s : ℝ) (hy : y ∈ Ioo 0 (capFor m)) :
    test m d (capFor m) (height m (capFor m)) (s,y) ≤ 2*P m (capFor m) y := by
  let M := capFor m
  have hn := kernelN_angle_pos hy.1.ne' s
  have hb : kernelN s y ≤ kernelN Real.pi y := by
    unfold kernelN; rw [Real.cos_pi]; exact sub_le_sub_left (Real.neg_one_le_cos _) _
  have hl (u : ℝ) : Real.log (kernelN 0 (M-y)) ≤ Real.log (kernelN u (M-y)) :=
    Real.log_le_log (Nzero hy.2) (by unfold kernelN; rw [Real.cos_zero]; exact sub_le_sub_left (Real.cos_le_one _) _)
  have hu : kernelU Real.pi y ≤ kernelU s y := add_le_add_left
    (div_le_div_of_nonneg_left (Real.sinh_nonneg_iff.mpr hy.1.le) hn hb) _
  have ha : 0 ≤ height m M := (show (0:ℝ) ≤ 20/11 by norm_num).trans (large_A hm)
  have hh : kernelW d M s y - 2*height m M*kernelU s y ≤ 2*B (height m M) M y := by
    change 2*M + 2*Real.log (kernelN s y) - Real.log (kernelN (s-d) (M-y)) -
      Real.log (kernelN (s+d) (M-y)) - 2*height m M * kernelU s y ≤ _
    unfold B
    linarith only [mul_le_mul_of_nonneg_left hu ha,Real.log_le_log hn hb,hl (s-d),hl (s+d)]
  unfold Source.test W V P
  dsimp only
  unfold M at hh
  linarith only [mul_le_mul_of_nonneg_left hh (Vertical.wpos m y).le]

theorem col_test (hm : 9 ≤ m) (e : Total m) (hd : d ∈ Icc 0 Real.pi)
    (hs : Regular d s) (hg : G s ∈ Ioc 0 (capFor m)) :
    cols G (test m d (capFor m) (height m (capFor m))) s < 0 := by
  obtain ⟨a,_,_⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
  have hU : Continuous (kernelU s) := continuous_const.add (Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt a))
  have hv : Continuous (fun y => V m (s,y)) := (weight_cont m).mul hU
  have hc := (Reflected.w_cont m hd hs (capFor m)).sub
    ((continuous_const (y := 2*height m (capFor m))).mul hv)
  have he := intervalIntegral.integral_mono_on_of_le_Ioo hg.1.le (hc.intervalIntegrable _ _)
    ((cap_int e hg).1.const_mul 2) (fun y hy => test_le hm d s ⟨hy.1,hy.2.trans_le hg.2⟩)
  rw [intervalIntegral.integral_const_mul] at he
  exact he.trans_lt (mul_neg_of_pos_of_neg two_pos (partial_sum hm e hg))

theorem negative {f : ℝ → ℝ} (hi : Integrable f phaseMeasure)
    (he : ∀ᵐ s ∂phaseMeasure, f s < 0) : (∫ s, f s ∂phaseMeasure) < 0 := by
  rw [← neg_pos,← integral_neg]
  apply (integral_pos_iff_support_of_nonneg_ae (he.mono (fun _ h => neg_nonneg.mpr h.le)) hi.neg).mpr
  have hs : (univ : Set ℝ) ≤ᵐ[phaseMeasure] Function.support (-f) :=
    he.mono (fun _ hx _ => (neg_pos.mpr hx).ne')
  refine lt_of_lt_of_le ?_ (measure_mono_ae hs)
  rw [phaseMeasure,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  exact ENNReal.ofReal_pos.mpr Real.pi_pos

theorem cap_wall (hm : 9 ≤ m) (e : Total m) (hd : d ∈ Icc 0 Real.pi)
    (hG : Measurable G) (hg : Cap G (capFor m) κ) (hp : ∀ s ∈ Ioc 0 Real.pi, 0 < G s) :
    H m G d (capFor m) < 0 := by
  have hi := test_int m (capFor m) (capFor m) (height m (capFor m)) hd
  rw [H,real_test m hG hg hd,block_eq hG hg hi]
  refine mul_neg_of_pos_of_neg (by positivity) (negative (cols_int hG hg hi) ?_)
  filter_upwards [regular_ae d] with s hs
  exact col_test hm e hd hs ⟨hp _ hs.1,(hg s hs.1).2.1⟩
#print axioms cap_wall

end
end VortexM2.Barrier
