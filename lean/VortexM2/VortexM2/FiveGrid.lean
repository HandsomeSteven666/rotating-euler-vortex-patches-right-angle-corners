import VortexM2.FiveGridError

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

theorem finite_upper (i j : ℕ) (hi : i ≤ 24) :
    big * finiteScore (node i) (node j) ≤ (tally i j:ℝ) + 1000000000000 := by
  have hp := mul_le_mul_of_nonneg_left pitch_lower (Nat.cast_nonneg (α := ℝ) i)
  have hq := mul_le_mul_of_nonneg_left pitch_precise (Nat.cast_nonneg (α := ℝ) j)
  have ha := (abs_le.mp (sample_le i)).2
  have hb := (abs_le.mp (sample_le j)).2
  have hw := sum_waves i j hi
  rw [grid_total,finiteScore,base,base]
  change _ ≤ node i at hp
  change node j ≤ _ at hq
  unfold delta big p₀ p₁ q₀ q₁ rise
  unfold scale at ha hb
  unfold big at hw
  linarith only [hp,hq,ha,hb,hw]

theorem grid (i j : ℕ) (h : 1 ≤ i) (hi : i ≤ 24) (hj : j ≤ 24) :
    finiteScore (node i) (node j) ≤ -1/10 := by
  have hh : (tally i j:ℝ) ≤ -110000000000000 := by exact_mod_cast tally_all i j h hi hj
  have he := finite_upper i j hi
  unfold big at he
  linarith only [he,hh]

theorem at_one (j : ℕ) (hj : j ≤ 1) : finiteScore (node 1) (node j) ≤ -28/100 := by
  have hh : (tally 1 j:ℝ) ≤ -285000000000000 := by
    interval_cases j
    · exact_mod_cast tally_start.2.1
    exact_mod_cast tally_start.2.2
  have he := finite_upper 1 j (by decide)
  unfold big at he
  linarith only [he,hh]

theorem at_zero (j : ℕ) (hj : j ≤ 1) : finiteScore (node 0) (node j) ≤ 0 := by
  interval_cases j
  · simp [finiteScore,base,node,partialSum,wave,tone]
  have hh : (tally 0 1:ℝ) ≤ -20000000000000 := by exact_mod_cast tally_start.1
  have he := finite_upper 0 1 (by decide)
  unfold big at he
  linarith only [he,hh]

#print axioms grid

end
end VortexM2.Five
