import VortexM2.PolarUnit

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}

def atan (a b : ℕ) :=
  if a ≤ b then angUnit a b else 2*angBase 256 - angUnit b a

theorem ang_bound (hb : 0 < b') (hab : a' ≤ b') :
    angUnit a' b' ≤ 2*angBase 256 := by
  have hh := (abs_le.mp (ang_unit_error hb hab)).1
  have ht := (abs_le.mp pi_error).2
  have hp : (0:ℝ) < b' := by exact_mod_cast hb
  have hx : (a':ℝ)/b' ≤ 1 := by
    rw [div_le_iff₀ hp, one_mul]
    exact_mod_cast hab
  have he := Real.arctan_le_arctan hx
  rw [Real.arctan_one] at he
  have hv : (angUnit a' b':ℝ)/scale ≤ ((2*angBase 256:ℕ):ℝ)/scale := by
    linarith only [hh,ht,he, Real.pi_gt_three,
      show (1:ℝ)/2^213 ≤ 1/4 by norm_num]
  exact_mod_cast (div_le_div_iff_of_pos_right scale_pos).mp hv

theorem atan_error (a : ℕ) (hb : 0 < b') :
    |Real.arctan ((a:ℝ)/b') - (atan a b':ℝ)/scale| ≤ 1/2^212 := by
  unfold atan
  split_ifs with ha
  · exact (ang_unit_error hb ha).trans (by norm_num)
  have hp : 0 < a := hb.trans (lt_of_not_ge ha)
  have he : (a:ℝ)/b' = ((b':ℝ)/a)⁻¹ := (inv_div _ _).symm
  rw [he,Real.arctan_inv_of_pos (by positivity), Nat.cast_sub (ang_bound hp (le_of_not_ge ha)),
    sub_div, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add pi_error (ang_unit_error hp (le_of_not_ge ha))).trans
    (by norm_num))

end
end VortexM2.Polar
