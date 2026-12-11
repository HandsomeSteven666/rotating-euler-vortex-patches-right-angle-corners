import VortexM2.RatElementaryEval

namespace VortexM2.RatInterval

def logTwoGrid (bits n : ℕ) : RatInterval := (logGrid bits n (point (1/2))).neg

theorem logTwoGrid_sound (bits n : ℕ) : (logTwoGrid bits n).Encloses (Real.log 2) := by
  have h := logGrid_sound bits n (encloses_point (1/2)) (by norm_num [point]) (by norm_num [point,midpoint]) (by norm_num [point,midpoint])
  have H := encloses_neg h
  have he : ((1/2:ℚ):ℝ)=(2:ℝ)⁻¹ := by norm_num
  rw [he,Real.log_inv,neg_neg] at H
  exact H

def logRescale (bits : ℕ) (a : RatInterval) (k : ℤ) : RatInterval :=
  divGrid bits a (point ((2:ℚ)^k))

def logScaledGrid (bits n : ℕ) (a : RatInterval) (k : ℤ) : RatInterval :=
  addGrid bits (logGrid bits n (logRescale bits a k)) (mulGrid bits (point (k:ℚ)) (logTwoGrid bits n))

theorem logRescale_sound (bits : ℕ) {a : RatInterval} {x : ℝ} (hx : a.Encloses x) (k : ℤ) :
    (logRescale bits a k).Encloses (x/((2:ℝ)^k)) := by
  have h : 0 < (point ((2:ℚ)^k)).lo := by change 0<(2:ℚ)^k; positivity
  exact encloses_divGrid h hx
    (by simpa only [Rat.cast_zpow,Rat.cast_ofNat] using encloses_point ((2:ℚ)^k)) bits

theorem logScaledGrid_sound (bits n : ℕ) {a : RatInterval} {x : ℝ} (hx : a.Encloses x)
    (hx0 : 0<x) (k : ℤ) (ha : 0<(logRescale bits a k).lo)
    (hL : (1/2:ℚ)≤(logRescale bits a k).midpoint)
    (hU : (logRescale bits a k).midpoint≤3/2) :
    (logScaledGrid bits n a k).Encloses (Real.log x) := by
  have hA := logGrid_sound bits n (logRescale_sound bits hx k) ha hL hU
  have hB := encloses_mulGrid
    (by simpa only [Rat.cast_intCast] using encloses_point (k:ℚ)) (logTwoGrid_sound bits n) bits
  have H := encloses_addGrid hA hB bits
  rw [Real.log_div hx0.ne' (by positivity), Real.log_zpow,sub_add_cancel] at H
  exact H

#print axioms logScaledGrid_sound
end VortexM2.RatInterval
