import VortexM2.SixCost

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

theorem end_cost (hz : z ∈ Icc level roof) (hk : k ∈ Icc (-1) 1) (hx : x ∈ Icc 0 1)
    (h : -k ≤ x) :
    endSum k x (cost true z) (area calm z) (area crest z) (area mark z)
        (area wave z) (area bend z) ≤ endBound k x := by
  have hx' : x ∈ Icc (-1) 1 := ⟨(by norm_num : (-1:ℝ) ≤ 0).trans hx.1,hx.2⟩
  have hq := q_mem hk hx'
  have h1 := sub_nonneg.mpr hx.2
  have h2 := sub_nonneg.mpr (unit_sq hx')
  have hz' : z ∈ Icc 0 roof := ⟨level_pos.le.trans hz.1,hz.2⟩
  have hc := mul_le_mul_of_nonneg_left (upper hz').2 (mul_nonneg hx.1 h1)
  rw [endSum,endBound]
  rcases le_total z seam with hp|hp
  · have hl : z ∈ Icc level seam := ⟨hz.1,hp⟩
    have ha := mul_le_mul_of_nonneg_left (short_A hl) (sq_nonneg x)
    have hb := mul_le_mul_of_nonneg_left ((cost_le hz').trans (short_B hl)) h2
    have hd := mul_le_mul_of_nonneg_left (lower hz).2.2 h1
    have hs := mul_le_mul_of_nonneg_left (lower hz).2.1 hq.1
    linarith only [ha,hb,hc,hd,hs,drive_short hz hx.1 h,hq.2,hx.1,sq_nonneg x]
  have hl : z ∈ Icc seam roof := ⟨hp,hz.2⟩
  have ha := mul_le_mul_of_nonneg_left (long_A hz) (sq_nonneg x)
  have hb := mul_le_mul_of_nonneg_left (long_B hl) h2
  have hd := mul_le_mul_of_nonneg_left (large hl).2.2 h1
  have hs := mul_le_mul_of_nonneg_left (large hl).2.1 hq.1
  linarith only [ha,hb,hc,hd,hs,drive_long (k := k) hl hx.1,hq.1,h1]

theorem late_bound (hk : k ≤ 0) (hx : x ∈ Icc 0 1) (h : -k ≤ x) :
    endBound k x ≤ 65/100*(2*x^2-1+k*x) := by
  have hd : drive k = k := by
    rw [drive]
    split
    next h' => rw [le_antisymm hk h']; ring
    exact rfl
  have ha : x^2 ≤ 1 := unit_sq ⟨(by norm_num : (-1:ℝ) ≤ 0).trans hx.1,hx.2⟩
  rw [endBound,hd,Q]
  linarith only [sq_nonneg (1-x),ha,mul_le_mul_of_nonpos_left h hk,
    mul_nonpos_of_nonpos_of_nonneg hk hx.1,sq_nonneg (k*x)]

end
end VortexM2.Six
