import VortexM2.SixRule

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def midBound (c : ℝ) := -96/100-1/10*c-8/10*c^2

theorem mid_cost (hz : z ∈ Icc level roof) (hc : 0 ≤ c) :
    midSum c (area calm z) (area mark z) (area wave z) ≤ midBound c := by
  have h : area calm z - area mark z ≤ -96/100 := by
    rcases le_total z seam with h|h
    · have hb := (cost_le ⟨level_pos.le.trans hz.1,hz.2⟩).trans (short_B ⟨hz.1,h⟩)
      linarith only [hb,(lower hz).2.2]
    linarith only [long_B ⟨h,hz.2⟩,(large ⟨h,hz.2⟩).2.2]
  rw [midSum,midBound]
  linarith only [h,mul_le_mul_of_nonneg_left (lower hz).2.2 hc,
    mul_le_mul_of_nonneg_left (lower hz).1 (sq_nonneg c),hc]

def drive (k : ℝ) := if 0 ≤ k then 3/2*k else k

def endBound (k x : ℝ) := 65/100*x^2-78/100*(1-x^2)+74/100*x*(1-x)
  -18/100*(1-x)-30/100*Q k x + drive k*x

theorem drive_short (hz : z ∈ Icc level roof) (hx : 0 ≤ x) (h : -k ≤ x) :
    k*x*area wave z ≤ drive k*x + 2/10*x^2 := by
  rw [drive]
  split
  next hk =>
    have hu := (upper ⟨level_pos.le.trans hz.1,hz.2⟩).1
    linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hk hx),sq_nonneg x]
  next hk =>
    have hl := mul_le_mul_of_nonpos_left (lower hz).1 (mul_nonpos_of_nonpos_of_nonneg
      (le_of_not_ge hk) hx)
    linarith only [hl,mul_le_mul_of_nonneg_right h hx]

theorem drive_long (hz : z ∈ Icc seam roof) (hx : 0 ≤ x) :
    k*x*area wave z ≤ drive k*x := by
  rw [drive]
  split
  next hk =>
    have hu := (upper ⟨(level_pos.trans zones.1).le.trans hz.1,hz.2⟩).1
    linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hk hx)]
  next hk =>
    have ht := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hk) hx
    linarith only [mul_le_mul_of_nonpos_left (large hz).1 ht,ht]

end
end VortexM2.Six
