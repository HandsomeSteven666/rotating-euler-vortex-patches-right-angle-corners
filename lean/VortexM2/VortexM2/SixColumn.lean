import VortexM2.SixEndCost

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem view (hd : d ∈ Icc 0 Real.pi) (hg : G ∈ profiles) (t : ℝ) :
    Integrable (cols G (source d t)) phaseMeasure ∧
    H 6 G d t = 1/(4*Real.pi) * ∫ s, cols G (source d t) s ∂phaseMeasure := by
  have he := cone.cap hg
  have i := test_int 6 roof t (height 6 t) hd
  refine ⟨cols_int hg.2.measurable he i,?_⟩
  rw [H,real_test 6 hg.2.measurable he hd,block_eq hg.2.measurable he i]

theorem compare_integral {f : ℝ → ℝ} (hd : d ∈ Icc 0 Real.pi) (hg : G ∈ profiles)
    (hi : Integrable f phaseMeasure) (he : (∫ s, f s ∂phaseMeasure) ≤ 0)
    (h : ∀ s, Regular d s → Regular Real.pi s → G s ∈ Icc 0 roof →
      cols G peak s - cols G (probe d) s ≤ f s) :
    H 6 G Real.pi roof ≤ H 6 G d level := by
  obtain ⟨i,h₁⟩ := view Arch.full_mem hg roof
  obtain ⟨j,h₂⟩ := view hd hg level
  rw [h₁,h₂]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_nonpos.mp
  rw [← integral_sub i j]
  apply le_trans _ he
  apply integral_mono_ae (i.sub j) hi
  filter_upwards [regular_ae d,regular_ae Real.pi] with s hs hr
  obtain ⟨ha,hb,_⟩ := cone.cap hg s hs.1
  exact h s hs hr ⟨ha,hb⟩

theorem column {f : ℝ → ℝ} (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (hr : Regular Real.pi s)
    (hx : G s ∈ Icc 0 roof) (i : Rule (G s) f a) (h : ∀ y ∈ Ioo 0 (G s), raw d s y ≤ f y)
    (ha : a ≤ b) : cols G peak s - cols G (probe d) s ≤ 2*b := by
  have j := col_int Arch.full_mem hr roof (G s)
  have r := col_int hd hs level (G s)
  have he := intervalIntegral.integral_mono_on_of_le_Ioo hx.1 (j.sub r) (i.int.const_mul 2)
    (fun y hy => (raw_eq d s y).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h y hy) (Vertical.wpos 6 y).le)
        two_pos.le))
  rw [intervalIntegral.integral_sub j r,intervalIntegral.integral_const_mul,i.sum] at he
  exact he.trans (mul_le_mul_of_nonneg_left ha two_pos.le)

theorem left_col (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (hr : Regular Real.pi s)
    (hx : G s ∈ Icc 0 roof) (h : s ≤ d) (hz : G s ≤ level) :
    cols G peak s - cols G (probe d) s ≤ 0 := by
  simpa only [mul_zero] using column hd hs hr hx (zero_rule (G s))
    (fun _ hy => front hd hs h ⟨hy.1,hy.2.trans_le hz⟩) le_rfl

theorem mid_col (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (hr : Regular Real.pi s)
    (hx : G s ∈ Icc 0 roof) (h : d ≤ s) (hz : level ≤ G s) (hc : 0 ≤ Real.cos s) :
    cols G peak s - cols G (probe d) s ≤ 2*midBound (Real.cos s) :=
  column hd hs hr hx (mid_rule _ _) (fun _ hy => bridge hd hs h hc hy.1)
    (mid_cost ⟨hz,hx.2⟩ hc)

theorem end_col (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (hr : Regular Real.pi s)
    (hx : G s ∈ Icc 0 roof) (h : d ≤ s) (hz : level ≤ G s) (hc : Real.cos s ≤ 0) :
    cols G peak s - cols G (probe d) s ≤ 2*endBound (Real.cos d) (-Real.cos s) :=
  column hd hs hr hx (end_rule hx _ _) (fun _ hy => back hd hs hc ⟨hy.1,hy.2.trans_le hx.2⟩)
    (end_cost ⟨hz,hx.2⟩ (cos_unit d) ⟨neg_nonneg.mpr hc,(neg_unit _).2⟩
      (neg_le_neg (Real.cos_le_cos_of_nonneg_of_le_pi hd.1 hs.1.2 h)))

end
end VortexM2.Six
