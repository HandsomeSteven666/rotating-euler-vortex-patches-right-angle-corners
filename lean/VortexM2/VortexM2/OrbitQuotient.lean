import VortexM2.OrbitNoise

open Set MeasureTheory Filter
namespace VortexM2.Orbit
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m k n j : ℕ}

theorem relative {q : ℝ} (hy : s^2/162 ≤ y) (he : |q| ≤ 32*noise s) :
    |q| ≤ 8192*eps*y := by
  have h : s^2 ≤ 162*y := by linarith only [hy]
  unfold noise at he
  linarith only [he,mul_le_mul_of_nonneg_left h ep.le,
    mul_nonneg ep.le (show 0 ≤ y from (div_nonneg (sq_nonneg s) (by norm_num)).trans hy)]

theorem half (hy : s^2/162 ≤ y) (he : |y-v| ≤ 32*noise s) : y/2 ≤ v := by
  have hh := relative hy he
  have hl : 0 ≤ y := (div_nonneg (sq_nonneg s) (by norm_num)).trans hy
  linarith only [(abs_le.mp hh).2,mul_le_mul_of_nonneg_right
    (by norm_num [eps] : 8192*eps ≤ 1/2) hl]

theorem log_cost (hs : 0 < s) (hy : s^2/162 ≤ y) (he : |y-v| ≤ 32*noise s) :
    |Real.log y - Real.log v| ≤ 16384*eps := by
  have hp := lt_of_lt_of_le (by positivity : 0 < s^2/162) hy
  rw [abs_sub_comm]
  have hx := relative hy he
  rw [abs_sub_comm] at hx
  exact (GlobalQ.relative hp (mul_nonneg (by norm_num) ep.le)
    (by norm_num [eps]) hx).trans_eq (by ring)

theorem quot_cost (hs : s ∈ Ioc 0 Real.pi) (hy : s^2/162 ≤ y)
    (hxy : s*|x/y| ≤ 26) (hx : |x-u| ≤ 32*noise s) (hv : |y-v| ≤ 32*noise s) :
    s*|x/y-u/v| ≤ 524288*eps := by
  have ht := hs.1
  have hp := lt_of_lt_of_le (by positivity : 0 < s^2/162) hy
  have hh := half hy hv
  have hq := lt_of_lt_of_le (half_pos hp) hh
  have he : x/y-u/v = (x-u + (x/y)*(v-y))/v := by field_simp; ring
  rw [he,abs_div,abs_of_pos hq,← mul_div_assoc,div_le_iff₀ hq]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ht.le).trans ?_
  rw [abs_mul,abs_sub_comm v,mul_add,← mul_assoc s |x/y|]
  refine (add_le_add (mul_le_mul (hs.2.trans Real.pi_lt_four.le) (relative hy hx)
    (abs_nonneg _) (by norm_num)) (mul_le_mul hxy (relative hy hv) (abs_nonneg _)
    (by norm_num))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hh ep.le,mul_pos ep hp]

end
end VortexM2.Orbit
