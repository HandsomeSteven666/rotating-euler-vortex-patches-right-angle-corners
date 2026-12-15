import VortexM2.ContactArcUpper

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem six_adjust (hm : 6 ≤ m) (hu : m ≤ 8) (hg : G ∈ Cell.band m) (ht : 0 < t) :
    4*Real.pi*((t-height m t)*flux m G) ≤ 140/100*t^2 := by
  have h := Flow.all_profiles (by omega) hu hg
  have hb := Vertical.rate_pos (by omega : 1 ≤ m)
  have hm' : 2/(m:ℝ) ≤ 2/6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (show (6:ℝ) ≤ m by exact_mod_cast hm)
  have hh : t-height m t ≤ t^2/6 := by
    rw [height,weight,neg_mul]
    linarith only [(hb_linear_gap_bounds hb ht).2,
      mul_le_mul_of_nonneg_right hm' (sq_nonneg t)]
  have hi := mul_le_mul hh h.2 h.1.le (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le,
    mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (sq_nonneg t)]

def sumBound (m : ℕ) (d t : ℝ) :=
  ((2-17/64)*d^2-d*t/5+(3/5-minMass m-94/300)*t^2) +
  ((13/5-17/64)*d^2 - (94/100*t^2-d^2)*(41/10) - 153/1000*t^2) +
  (4/100*d^2-3198/1000*(t^2-d^2))

theorem full_integral (hd : d ∈ Arc.Inner) (ht : Tall m d t) :
    Integrable (upperBound m d t) (heightMeasure (8/5)) ∧
    (∫ y, upperBound m d t y ∂heightMeasure (8/5)) ≤ sumBound m d t := by
  obtain ⟨i,hi⟩ := left_integral hd ht
  obtain ⟨j,hj⟩ := middle_integral hd ht
  obtain ⟨k,hk⟩ := tail_integral hd ht
  have l : Integrable (fun y => clip t (leftPart m d t) y + bodyPart d t y)
      (heightMeasure (8/5)) := i.add j
  refine ⟨l.add k,?_⟩
  unfold upperBound
  rw [integral_add l k,integral_add i j]
  exact add_le_add (add_le_add hi hj) hk

theorem strict_margin (hm : 5 ≤ m) (hu : m ≤ 8) (hg : G ∈ Cell.band m)
    (hd : d ∈ Arc.Inner) (ht : Tall m d t) :
    sumBound m d t + 4*Real.pi*((t-height m t)*flux m G) < -(47/1000)*d^2 := by
  have hp := hd.1
  have h := (tall_bounds hd ht).1
  have hl := ht.1
  unfold sumBound
  by_cases e : m = 5
  · rw [minTop,if_pos e] at hl
    rw [minMass,if_pos e]
    linarith only [Edge.adjust hm hu hg h,mul_le_mul_of_nonneg_left hl hp.le,
      pow_le_pow_left₀ (by positivity) hl 2,sq_pos_of_pos hp]
  rw [minTop,if_neg e] at hl
  rw [minMass,if_neg e]
  linarith only [six_adjust (by omega) hu hg h,mul_le_mul_of_nonneg_left hl hp.le,
    pow_le_pow_left₀ (by positivity) hl 2,sq_pos_of_pos hp]

end
end VortexM2.ContactArc
