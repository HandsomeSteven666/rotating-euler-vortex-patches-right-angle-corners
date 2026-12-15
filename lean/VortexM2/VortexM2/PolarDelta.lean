import VortexM2.PolarSmall

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}

theorem log_ratio (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y =
      Real.log ((1+(x-y)/(x+y))/(1-(x-y)/(x+y))) := by
  rw [← Real.log_div hx.ne' hy.ne']
  congr 1
  have hp := add_pos hx hy
  have hs : 0 < 1 - (x-y)/(x+y) := by
    rw [sub_pos,div_lt_iff₀ hp,one_mul]
    linarith
  rw [eq_div_iff hs.ne']
  field_simp
  ring

theorem ang_ratio (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.arctan x - Real.arctan y = Real.arctan ((x-y)/(1+x*y)) := by
  have hh : x*(-y) < 1 := by rw [mul_neg]; linarith only [mul_nonneg hx hy]
  rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add hh, mul_neg, sub_neg_eq_add,
    ← sub_eq_add_neg]

def fraction (k : ℕ) := (k:ℝ) / 256

theorem log_step (k : ℕ) :
    |Real.log (1+fraction (k+1)) - Real.log (1+fraction k) -
       (logStep 1 (513+2*k):ℝ)/scale| ≤ 1/2^222 := by
  have hx : 0 < 1+fraction (k+1) := by unfold fraction; positivity
  have hy : 0 < 1+fraction k := by unfold fraction; positivity
  rw [log_ratio hx hy]
  apply short_log (by positivity)
  · unfold fraction
    push_cast
    field_simp
    ring
  · rw [show (1+fraction (k+1)-(1+fraction k)) /
          (1+fraction (k+1)+(1+fraction k)) = 1 / (513+2*(k:ℝ)) by
          unfold fraction; push_cast; field_simp; ring]
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num)
      (by linarith [Nat.cast_nonneg (α:=ℝ) k])⟩

theorem angle_step (k : ℕ) :
    |Real.arctan (fraction (k+1)) - Real.arctan (fraction k) -
      (angle 256 (65536+k*(k+1)):ℝ)/scale| ≤ 1/2^222 := by
  have hx : 0 ≤ fraction (k+1) := by unfold fraction; positivity
  have hy : 0 ≤ fraction k := by unfold fraction; positivity
  have he : (fraction (k+1)-fraction k)/(1+fraction (k+1)*fraction k) =
      (256:ℝ)/(65536+k*((k:ℝ)+1)) := by
    unfold fraction
    push_cast
    field_simp
    ring
  rw [ang_ratio hx hy, he]
  apply short_angle (by positivity)
  · push_cast; rfl
  · refine ⟨by positivity,?_⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [show 0 ≤ (k:ℝ)*(k+1) by positivity]

end
end VortexM2.Polar
