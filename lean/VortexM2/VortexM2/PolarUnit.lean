import VortexM2.PolarIndex

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}

theorem log_unit_error (hb : 0 < b') (hab : a' ≤ b') :
    |Real.log (1+(a':ℝ)/b') - (logUnit a' b':ℝ)/scale| ≤ 1/2^213 := by
  have hd : 256*b' ≤ logDen a' b' := by unfold logDen; omega
  have hp : (0:ℝ) < b' := by exact_mod_cast hb
  have h := short_log (a':=rem a' b') (b':=logDen a' b') (by omega)
    rfl (interval hb hd)
  refine accumulate_bound (grid_error (index_le hb hab)).1 ?_
  rw [log_ratio (by positivity) (by unfold fraction; positivity)]
  have he : (1+(a':ℝ)/b' - (1+fraction (index a' b'))) /
      (1+(a':ℝ)/b' + (1+fraction (index a' b'))) =
      (rem a' b':ℝ)/logDen a' b' := by
    rw [rem_real,logDen,fraction]
    push_cast
    field_simp
    ring
  rw [he]
  exact h

theorem ang_unit_error (hb : 0 < b') (hab : a' ≤ b') :
    |Real.arctan ((a':ℝ)/b') - (angUnit a' b':ℝ)/scale| ≤ 1/2^213 := by
  have hd : 256*b' ≤ angDen a' b' := Nat.le_add_right _ _
  have hp : (0:ℝ) < b' := by exact_mod_cast hb
  have h := short_angle (a':=rem a' b') (b':=angDen a' b') (by omega)
    rfl (interval hb hd)
  refine accumulate_bound (grid_error (index_le hb hab)).2 ?_
  rw [ang_ratio (by positivity) (by unfold fraction; positivity)]
  have he : ((a':ℝ)/b' - fraction (index a' b')) /
      (1+(a':ℝ)/b' * fraction (index a' b')) =
      (rem a' b':ℝ)/angDen a' b' := by
    rw [rem_real,angDen,fraction]
    push_cast
    field_simp
    ring
  rw [he]
  exact h

end
end VortexM2.Polar
