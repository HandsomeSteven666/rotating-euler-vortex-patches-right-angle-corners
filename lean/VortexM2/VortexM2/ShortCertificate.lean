import VortexM2.ShortEvidence
import VortexM2.RecenterGraph

namespace VortexM2
open QPoly

private theorem weight_times_full_of_local {z r B w : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hzr : z ≤ r)
    (hw : radialWeight z ≤ w) (hp : |shortPoly z| ≤ B)
    (hw0 : 0 ≤ w) (h : w*(B+r*(1753/25000000000000 : ℝ)) ≤ 1/625000000) :
    radialWeight z * |centerDiffPoly z| ≤ 1/625000000 := by
  have h1 := short_poly_error hz0 hz1
  have h2 := mul_le_mul_of_nonneg_right hzr (by norm_num : 0 ≤ (1753/25000000000000 : ℝ))
  exact (mul_le_mul hw (h1.trans (add_le_add hp h2)) (abs_nonneg _) hw0).trans h

theorem short_recenter_bound_chart :
    ∀ z : ℝ, 0 < z → z ≤ 1 → radialWeight z * |centerDiffPoly z| ≤ (1/625000000 : ℝ) := by
  intro z h0 h10
  by_cases h1 : z ≤ 1/4
  · exact weight_times_full_of_local h0.le h10 h1
      (radialWeight_le_one z)
      (by have hv := short_interval (0) (1/4) (67669/100000000000000) (by norm_num) shortLeaf0_checked
          exact hv z (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact h0.le) (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact h1))
      (by norm_num) (by norm_num)
  by_cases h2 : z ≤ 3/8
  · exact weight_times_full_of_local h0.le h10 h2
      (radialWeight_bound (a := 1/4) (w := 9879/10000) (by norm_num) (le_of_not_ge h1) (by norm_num) (by norm_num) (by norm_num))
      (by have hv := short_interval (1/4) (3/8) (32467/25000000000000) (by norm_num) shortLeaf1_checked
          exact hv z (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact (le_of_not_ge h1)) (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact h2))
      (by norm_num) (by norm_num)
  by_cases h3 : z ≤ 7/16
  · exact weight_times_full_of_local h0.le h10 h3
      (radialWeight_bound (a := 3/8) (w := 9509/10000) (by norm_num) (le_of_not_ge h2) (by norm_num) (by norm_num) (by norm_num))
      (by have hv := short_interval (3/8) (7/16) (38293/25000000000000) (by norm_num) shortLeaf2_checked
          exact hv z (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact (le_of_not_ge h2)) (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact h3))
      (by norm_num) (by norm_num)
  by_cases h4 : z ≤ 1/2
  · exact weight_times_full_of_local h0.le h10 h4
      (radialWeight_bound (a := 7/16) (w := 9259/10000) (by norm_num) (le_of_not_ge h3) (by norm_num) (by norm_num) (by norm_num))
      (by have hv := short_interval (7/16) (1/2) (167059/100000000000000) (by norm_num) shortLeaf3_checked
          exact hv z (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact (le_of_not_ge h3)) (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact h4))
      (by norm_num) (by norm_num)
  by_cases h5 : z ≤ 9/16
  · exact weight_times_full_of_local h0.le h10 h5
      (radialWeight_bound (a := 1/2) (w := 449/500) (by norm_num) (le_of_not_ge h4) (by norm_num) (by norm_num) (by norm_num))
      (by have hv := short_interval (1/2) (9/16) (173069/100000000000000) (by norm_num) shortLeaf4_checked
          exact hv z (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact (le_of_not_ge h4)) (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact h5))
      (by norm_num) (by norm_num)
  by_cases h6 : z ≤ 5/8
  · exact weight_times_full_of_local h0.le h10 h6
      (radialWeight_bound (a := 9/16) (w := 217/250) (by norm_num) (le_of_not_ge h5) (by norm_num) (by norm_num) (by norm_num))
      (by have hv := short_interval (9/16) (5/8) (43561/25000000000000) (by norm_num) shortLeaf5_checked
          exact hv z (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact (le_of_not_ge h5)) (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact h6))
      (by norm_num) (by norm_num)
  by_cases h7 : z ≤ 3/4
  · exact weight_times_full_of_local h0.le h10 h7
      (radialWeight_bound (a := 5/8) (w := 4181/5000) (by norm_num) (le_of_not_ge h6) (by norm_num) (by norm_num) (by norm_num))
      (by have hv := short_interval (5/8) (3/4) (3483/2000000000000) (by norm_num) shortLeaf6_checked
          exact hv z (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact (le_of_not_ge h6)) (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact h7))
      (by norm_num) (by norm_num)
  by_cases h8 : z ≤ 7/8
  · exact weight_times_full_of_local h0.le h10 h8
      (radialWeight_bound (a := 3/4) (w := 479/625) (by norm_num) (le_of_not_ge h7) (by norm_num) (by norm_num) (by norm_num))
      (by have hv := short_interval (3/4) (7/8) (84033/50000000000000) (by norm_num) shortLeaf7_checked
          exact hv z (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact (le_of_not_ge h7)) (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact h8))
      (by norm_num) (by norm_num)
  by_cases h9 : z ≤ 15/16
  · exact weight_times_full_of_local h0.le h10 h9
      (radialWeight_bound (a := 7/8) (w := 273/400) (by norm_num) (le_of_not_ge h8) (by norm_num) (by norm_num) (by norm_num))
      (by have hv := short_interval (7/8) (15/16) (327/195312500000) (by norm_num) shortLeaf8_checked
          exact hv z (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact (le_of_not_ge h8)) (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact h9))
      (by norm_num) (by norm_num)
  · exact weight_times_full_of_local h0.le h10 h10
      (radialWeight_bound (a := 15/16) (w := 627/1000) (by norm_num) (le_of_not_ge h9) (by norm_num) (by norm_num) (by norm_num))
      (by have hv := short_interval (15/16) (1) (2361/1000000000000) (by norm_num) shortLeaf9_checked
          exact hv z (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact (le_of_not_ge h9)) (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact h10))
      (by norm_num) (by norm_num)

theorem recenter_shift_norm_bound_short : ‖recenteringGraph.1‖ ≤ (1/625000000 : ℝ) :=
  recentering_graph_bound_of_pointwise (recentering_bound_of_polynomial_leaves short_recenter_bound_chart)

theorem new_center_exact_shift_short (d : PhaseInterval) :
    newCenter d = oldCenter d + perturbation recenteringGraph d := by
  rw [recenteringGraph_matches]
  ring

end VortexM2

#print axioms VortexM2.short_recenter_bound_chart
#print axioms VortexM2.recenter_shift_norm_bound_short
