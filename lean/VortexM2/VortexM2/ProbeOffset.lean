import VortexM2.ProbePrefixes

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def quad (y : ℝ) := 1-(y-level)^2/9
def offset (y : ℝ) := weight 7 y*quad y
def poly (y : ℝ) := 7/18*y^2+14/9*y+203/72

theorem recip (ht : |x| ≤ 13/5) : 1/Real.cosh x ≤ 1-x^2/9 := by
  have hc := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hc
  have h : x^2 ≤ 7 := hc.trans (by norm_num)
  have hp : 0 ≤ 1-x^2/9 := by linarith only [h]
  rw [div_le_iff₀ (Real.cosh_pos _)]
  have h1 := mul_le_mul_of_nonneg_left (Wedge.cosh_low x) hp
  have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg x)
  linarith only [h1,h2]

theorem sec_bound (hy : y ∈ Icc 0 roof) :
    1/Real.cosh (y-level) ≤ quad y := by
  apply recip
  unfold level
  have hh : y ≤ 41/10 := hy.2
  exact abs_le.mpr ⟨by linarith [hy.1],by linarith⟩

theorem d_offset (y : ℝ) :
    HasDerivAt (fun x => weight 7 x*poly x) (offset y) y := by
  have hd := ((((hasDerivAt_pow 2 y).const_mul (7/18)).add
    ((hasDerivAt_id' y).const_mul (14/9))).add_const (203/72))
  unfold offset poly
  convert (dw 7 y).mul hd using 1
  unfold quad level
  norm_num
  ring

theorem offset_cont : Continuous offset :=
  (weight_cont 7).mul (by unfold quad; fun_prop)

theorem offset_total : (∫ y in (0:ℝ)..roof, offset y) ≤ 21/10 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d_offset y)
    (offset_cont.intervalIntegrable _ _),show weight 7 0 = 1 by simp [weight]]
  have h := wR.2
  unfold poly roof at *
  linarith only [h]

theorem offset_le (hx : x ∈ Icc 0 roof) : (∫ y in (0:ℝ)..x, offset y) ≤ 21/10 := by
  have i := offset_cont.intervalIntegrable (μ := volume)
  have h : 0 ≤ ∫ y in x..roof, offset y := by
    apply intervalIntegral.integral_nonneg hx.2
    intro y hy
    exact mul_nonneg (Vertical.wpos _ _).le
      ((by positivity : 0 ≤ 1/Real.cosh (y-level)).trans (sec_bound ⟨hx.1.trans hy.1,hy.2⟩))
  have he := offset_total
  rw [← intervalIntegral.integral_add_adjacent_intervals (i _ x) (i _ _)] at he
  exact (le_add_of_nonneg_right h).trans he

end
end VortexM2.Probe
