import VortexM2.RimRight

open Set MeasureTheory Filter
namespace VortexM2.Rim
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (logs)

theorem paired_cap (hd : Edge d) (hs : Edge s) (hv : v ≠ 0) (he : Real.cosh v ≤ c) :
    logs d v s ≤ Real.log (c-49/50) :=
  (paired_edge hd hs hv).trans (Real.log_le_log (by linarith [Real.one_le_cosh v])
    (sub_le_sub_right he _))

theorem pair_mid (ha : Edge a) (hb : Edge b) (hs : Edge s) (hy : RegularY y)
    (hx : y ∈ Icc low high) :
    logs a (low-y) s + logs b (high-y) s ≤ Real.log (11/100) + Real.log (1/20) := by
  have l := sub_ne_zero.mpr hy.2.2.1
  have h := sub_ne_zero.mpr hy.2.2.2
  have h₁ := hx.1
  have h₂ := hx.2
  unfold low at h₁
  unfold high at h₂
  rw [show (11:ℝ)/100 = 109/100-49/50 by norm_num,
      show (1:ℝ)/20 = 103/100-49/50 by norm_num]
  rcases le_total y (13/15) with he|he
  · rw [add_comm]
    exact add_le_add (paired_cap hb hs h (cosh2 (by unfold high;rw [abs_le];constructor <;> linarith)))
      (paired_cap ha hs l (cosh1 (by unfold low;rw [abs_le];constructor <;> linarith)))
  exact add_le_add (paired_cap ha hs l (cosh2 (by unfold low;rw [abs_le];constructor <;> linarith)))
    (paired_cap hb hs h (cosh1 (by unfold high;rw [abs_le];constructor <;> linarith)))

theorem mid_logs : 2/3 + Real.log (11/100) + Real.log (1/20) - Real.log (19/10) ≤ -5 := by
  have he : Real.exp (17/3) ∈ Icc 280 300 := by
    simpa using Arch.exp_bounds (arg := 17/3) (l := 280) (h := 300)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hh : 17/3 + Real.log (11/100) + Real.log (1/20) ≤ Real.log (19/10) := by
    rw [← Real.exp_le_exp,Real.exp_add,Real.exp_add,Real.exp_log (by norm_num),
      Real.exp_log (by norm_num),Real.exp_log (by norm_num)]
    linarith only [he.2]
  linarith only [hh]

theorem point_mid (ha : Edge a) (hb : Edge b) (hs : Edge s) (hy : RegularY y)
    (hx : y ∈ Icc low high) : Q a b y s ≤ -5 := by
  have hq := Real.log_le_log (by norm_num : (0:ℝ) < 19/10)
    (show 19/10 ≤ kernelN s y by rw [kernelN]; linarith [Real.one_le_cosh y,cos_edge hs])
  have he := farther (show 4/3 ≤ roof-y by
    have h := hx.2; unfold high at h;unfold roof;linarith)
  have hp : 0 ≤ Real.log (Real.cosh (roof-y)+Real.cos s) :=
    Real.log_nonneg (by linarith only [he,Real.neg_one_le_cos s])
  unfold Q
  linarith only [pair_mid ha hb hs hy hx,hq,hp,mid_logs]

end
end VortexM2.Rim
