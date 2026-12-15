import VortexM2.ArchPoint

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

theorem col_int (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (t x : ℝ) :
    IntervalIntegrable (fun y => source d t (s,y)) volume 0 x := by
  obtain ⟨a,_,_⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
  have hU : Continuous (kernelU s) := continuous_const.add (Real.continuous_sinh.div
    (Real.continuous_cosh.sub continuous_const) (kernelN_ne_of_cos_lt a))
  have hv : Continuous (fun y => V 8 (s,y)) := (weight_cont 8).mul hU
  have hc := (Reflected.w_cont 8 hd hs t).sub
    ((continuous_const (y := 2*height 8 t)).mul hv)
  exact hc.intervalIntegrable _ _

theorem full_mem : Real.pi ∈ Icc 0 Real.pi := right_mem_Icc.mpr Real.pi_pos.le
theorem half_mem : mid ∈ Icc 0 Real.pi := ⟨mid_mem.1.le,mid_mem.2⟩

theorem col_le (ht : t ∈ Ioc 0 1) (hs : Regular mid s) (hr : Regular Real.pi s)
    (hg : G s ∈ Icc 0 roof) : cols G peak s ≤ cols G (half t) s := by
  obtain ⟨i,h⟩ := claim_cut ⟨ht.1.le,ht.2⟩ hg
  have j := col_int full_mem hr roof (G s)
  have k := col_int half_mem hs t (G s)
  have hu := intervalIntegral.integral_mono_on_of_le_Ioo hg.1 (j.sub k) (i.const_mul 2)
    (fun _ hy => point ht hs ⟨hy.1,hy.2.trans_le hg.2⟩)
  rw [intervalIntegral.integral_sub j k,intervalIntegral.integral_const_mul] at hu
  exact sub_nonpos.mp (hu.trans (mul_nonpos_of_nonneg_of_nonpos two_pos.le h))

theorem view (hd : d ∈ Icc 0 Real.pi) (hg : G ∈ strip lo (hi roof)) (t : ℝ) :
    Integrable (cols G (source d t)) phaseMeasure ∧
    H 8 G d t = 1/(4*Real.pi) * ∫ s, cols G (source d t) s ∂phaseMeasure := by
  have he := (cone (by norm_num [roof] : roof ∈ Icc 1 6)).cap hg
  have i := test_int 8 roof t (height 8 t) hd
  refine ⟨cols_int hg.2.measurable he i,?_⟩
  rw [H,real_test 8 hg.2.measurable he hd,block_eq hg.2.measurable he i]

theorem low_case (hg : G ∈ strip lo (hi roof)) (ht : t ∈ Ioc 0 1) :
    H 8 G Real.pi roof ≤ H 8 G mid t := by
  obtain ⟨i,h⟩ := view full_mem hg roof
  obtain ⟨j,k⟩ := view half_mem hg t
  rw [h,k]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono_ae i j
  filter_upwards [regular_ae mid,regular_ae Real.pi] with s hs hr
  obtain ⟨ha,hb,_⟩ := (cone (by norm_num [roof] : roof ∈ Icc 1 6)).cap hg s hs.1
  exact col_le ht hs hr ⟨ha,hb⟩

#print axioms low_case

end
end VortexM2.Arch
