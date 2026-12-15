import VortexM2.ProbeKernel

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem fee_total (hx : x ∈ Icc 0 roof) (u k : ℝ) :
    IntervalIntegrable (feeLine u k) volume 0 x ∧
    (∫ y in (0:ℝ)..x, feeLine u k y) =
      (1-u)*cost true x + u*cost false x + k*(∫ y in (0:ℝ)..x, offset y) := by
  have i := (parts (full true).1 hx).1.const_mul (1-u)
  have j := (parts (full false).1 hx).1.const_mul u
  have r := (offset_cont.intervalIntegrable (μ := volume) 0 x).const_mul k
  refine ⟨(i.add j).add r,?_⟩
  unfold feeLine
  rw [intervalIntegral.integral_add (i.add j) r,intervalIntegral.integral_add i j,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  rfl

theorem column (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (hr : Regular Real.pi s)
    (hx : G s ∈ Icc 0 roof) (hu : u ∈ Icc 0 1) (ha : u ≤ 1+Real.cos s)
    (hk : 0 ≤ k) (hb : -(Real.cos d*Real.cos s) ≤ k) (hz : cost false (G s) ≤ z) :
    cols G peak s - cols G (probe d) s ≤ 2*(u*z+k*(21/10)) := by
  obtain ⟨i,h⟩ := fee_total hx u k
  have j := col_int Arch.full_mem hr roof (G s)
  have r := col_int hd hs level (G s)
  have he := intervalIntegral.integral_mono_on_of_le_Ioo hx.1 (j.sub r) (i.const_mul 2)
    (fun _ hy => pointwise hd hs ⟨hy.1,hy.2.trans_le hx.2⟩ hu ha hk hb)
  rw [intervalIntegral.integral_sub j r,intervalIntegral.integral_const_mul,h] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  exact add_le_add ((add_le_of_nonpos_left
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.2) (nonpos true hx))).trans
    (mul_le_mul_of_nonneg_left hz hu.1))
    (mul_le_mul_of_nonneg_left (offset_le hx) hk)

theorem view (hd : d ∈ Icc 0 Real.pi) (hg : G ∈ profiles) (t : ℝ) :
    Integrable (cols G (source d t)) phaseMeasure ∧
    H 7 G d t = 1/(4*Real.pi) * ∫ s, cols G (source d t) s ∂phaseMeasure := by
  have he := cone.cap hg
  have i := test_int 7 roof t (height 7 t) hd
  refine ⟨cols_int hg.2.measurable he i,?_⟩
  rw [H,real_test 7 hg.2.measurable he hd,block_eq hg.2.measurable he i]

theorem compare_integral {f : ℝ → ℝ} (hd : d ∈ Icc 0 Real.pi) (hg : G ∈ profiles)
    (hi : Integrable f phaseMeasure) (he : (∫ s, f s ∂phaseMeasure) ≤ 0)
    (h : ∀ s, Regular d s → Regular Real.pi s → G s ∈ Icc 0 roof →
      cols G peak s - cols G (probe d) s ≤ f s) :
    H 7 G Real.pi roof ≤ H 7 G d level := by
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

theorem mid_compare (hg : G ∈ profiles) : H 7 G Real.pi roof ≤ H 7 G Arch.mid level := by
  apply compare_integral Arch.half_mem hg (integrable_const (0:ℝ)) (by simp)
  intro s hs hr hx
  have he := column Arch.half_mem hs hr hx (left_mem_Icc.mpr zero_le_one)
    (by linarith [Real.neg_one_le_cos s]) (le_refl (0:ℝ))
    (by rw [Arch.mid,Real.cos_pi_div_two]; simp) (nonpos false hx)
  simpa using he

end
end VortexM2.Probe
