import VortexM2.ExactPolynomial
import Mathlib.Data.Rat.BigOperators

namespace VortexM2
namespace QPoly

theorem bernCoeff_cast (p : P) (n j : ℕ) :
    (bernCoeff p n j : ℝ) = (Finset.range (n+1)).sum
      (fun k => (p.getD k 0 : ℝ) * ((j.choose k : ℝ)/(n.choose k : ℝ))) := by
  have hr : (List.range (n+1)).toFinset = Finset.range (n+1) := by ext k; simp
  simp only [bernCoeff, Rat.cast_list_sum, List.map_map, Function.comp_def, Rat.cast_mul,
    Rat.cast_div, Rat.cast_natCast, fastChoose_eq]
  rw [← List.sum_toFinset _ List.nodup_range, hr]

theorem leafChecks_sound (p : P) (n : ℕ) (bound : ℚ) (hb : leafChecks p n bound = true)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : |eval p x| ≤ (bound : ℝ) := by
  have h := Bool.and_eq_true_iff.mp hb
  have hn : p.length = n+1 := beq_iff_eq.mp h.1
  have hm := List.all_eq_true.mp h.2
  have hlow (j : ℕ) (hj : j < n+1) : -(bound : ℝ) ≤ (bernCoeff p n j : ℝ) := by
    have z := Bool.and_eq_true_iff.mp (hm j (List.mem_range.mpr hj))
    exact_mod_cast (of_decide_eq_true z.1)
  have hhigh (j : ℕ) (hj : j < n+1) : (bernCoeff p n j : ℝ) ≤ (bound : ℝ) := by
    have z := Bool.and_eq_true_iff.mp (hm j (List.mem_range.mpr hj))
    exact_mod_cast (of_decide_eq_true z.2)
  have hc := bernstein_convex_enclosure n (fun j => (bernCoeff p n j : ℝ)) hx0 hx1 hlow hhigh
  have hev : (Finset.range (n+1)).sum
        (fun j => (bernCoeff p n j : ℝ)*bernBasis n j x) = eval p x := by
    simp only [bernCoeff_cast, power_combination_in_bernstein, eval_eq_sum, hn]
  rw [hev] at hc
  exact abs_le.mpr hc

theorem checked_interval (a b : ℚ) (n : ℕ) (bound : ℚ)
    (hab : a < b) (hc : leafChecks (restrictedFast a b) n bound = true) :
    ∀ z : ℝ, (a : ℝ) ≤ z → z ≤ (b : ℝ) → |centerDiffPoly z| ≤ (bound : ℝ) := by
  intro z hz0 hz1
  have hab' : 0 < (b : ℝ)-(a : ℝ) := by exact_mod_cast (sub_pos.mpr hab)
  let t := (z-(a : ℝ))/((b : ℝ)-(a : ℝ))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz0) hab'.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hab').mpr (by linarith)
  have hv := leafChecks_sound _ _ _ hc ht0 ht1
  rw [eval_restrictedFast] at hv
  have hv' : (a : ℝ)+((b-a : ℚ) : ℝ)*t = z := by
    rw [Rat.cast_sub]
    dsimp [t]
    field_simp [hab'.ne']
  rw [hv'] at hv
  exact hv

end QPoly
end VortexM2

#print axioms VortexM2.QPoly.checked_interval
