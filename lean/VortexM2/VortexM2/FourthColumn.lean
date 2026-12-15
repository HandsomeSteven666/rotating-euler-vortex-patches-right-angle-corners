import VortexM2.FourthCharge

open Set MeasureTheory Filter
namespace VortexM2.Fourth
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Five (corr decay freq Side)

abbrev top (t : ℝ) := W 4 Real.pi t
def col (t z s : ℝ) := ∫ y in (0:ℝ)..z, top t (s,y)

theorem reg (hs : s ∈ Ioo 0 Real.pi) : Regular Real.pi s :=
  ⟨⟨hs.1,hs.2.le⟩,hs.2.ne,by linarith [hs.2]⟩

theorem col_int (hs : s ∈ Ioo 0 Real.pi) (t a b : ℝ) :
    IntervalIntegrable (fun y => top t (s,y)) volume a b :=
  (Reflected.w_cont 4 Arch.full_mem (reg hs) t).intervalIntegrable _ _

theorem col_mono (ha : a ∈ Ioo 0 Real.pi) (hb : b ∈ Ioo 0 Real.pi) (hs : a ≤ b)
    (hy : y ∈ Icc 0 t) (hz : z ∈ Icc 0 t) (hh : y ≤ z) :
    kernelW Real.pi t a y ≤ kernelW Real.pi t b z := by
  have hm := Real.cos_le_cos_of_nonneg_of_le_pi ha.1.le hb.2.le hs
  have hp := regular_cos_angles Arch.full_mem (reg ha).1 (reg ha).2.1 (reg ha).2.2
  have hq := (regular_cos_angles Arch.full_mem (reg hb).1 (reg hb).2.1 (reg hb).2.2).2.1
  rw [Real.cos_sub_pi] at hq
  have h1 : Real.cosh y ≤ Real.cosh z := Real.cosh_le_cosh.mpr (by
    rwa [abs_of_nonneg hy.1,abs_of_nonneg hz.1])
  have h2 : Real.cosh (t-z) ≤ Real.cosh (t-y) := Real.cosh_le_cosh.mpr (by
    rw [abs_of_nonneg (sub_nonneg.mpr hz.2),abs_of_nonneg (sub_nonneg.mpr hy.2)]
    exact sub_le_sub_left hh t)
  rw [top_eq,top_eq]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  exact sub_le_sub (add_le_add le_rfl (Real.log_le_log
    (by linarith [hp.1,Real.one_le_cosh y]) (sub_le_sub h1 hm)))
    (Real.log_le_log (by linarith [Real.one_le_cosh (t-z)]) (add_le_add h2 hm))

theorem whole_mono (ht : 0 ≤ t) : MonotoneOn (col t t) (Ioo 0 Real.pi) := by
  intro s hs r hr hd
  exact intervalIntegral.integral_mono_on ht (col_int hs _ _ _) (col_int hr _ _ _)
    (fun y hy => mul_le_mul_of_nonneg_left (col_mono hs hr hd hy hy le_rfl)
      (Vertical.wpos _ _).le)

theorem partial_le (hs : s ∈ Ioo 0 Real.pi) (hz : z ∈ Icc 0 t) :
    col t z s ≤ max 0 (col t t s) := by
  rcases le_total (kernelW Real.pi t s z) 0 with h|h
  · apply le_trans _ (le_max_left _ _)
    rw [col,← neg_nonneg,← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hz.1 (fun y hy => neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (Vertical.wpos _ _).le
        ((col_mono hs hs le_rfl ⟨hy.1,hy.2.trans hz.2⟩ hz hy.2).trans h)))
  apply le_trans _ (le_max_right _ _)
  rw [col,col,← intervalIntegral.integral_add_adjacent_intervals
    (col_int hs _ 0 z) (col_int hs _ z t)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hz.2 (fun y hy =>
    mul_nonneg (Vertical.wpos _ _).le
      (h.trans (col_mono hs hs le_rfl hz ⟨hz.1.trans hy.1,hy.2⟩ hy.1))))

end
end VortexM2.Fourth
