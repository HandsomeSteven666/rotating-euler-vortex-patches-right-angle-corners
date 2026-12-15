import VortexM2.TailSquares
import VortexM2.TailSizes
import VortexM2.MellinAlgebra

open Set MeasureTheory Filter
namespace VortexM2.Bridge
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ}

theorem c_bound (x : ℝ) : |mellinC x| ≤ 1 := by
  rw [mellinC,abs_div,abs_of_pos (by positivity : 0 < 1+x^2),div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith only [sq_nonneg (x-1),sq_nonneg (x+1)]

theorem c_change (x y : ℝ) : |mellinC x - mellinC y| ≤ 2 * |x-y| := by
  have he : mellinC x - mellinC y = 2*(x-y)*((1-x*y)/((1+x^2)*(1+y^2))) := by
    rw [mellinC,mellinC]
    have hx : 0 < 1+x^2 := by positivity
    have hy : 0 < 1+y^2 := by positivity
    field_simp
    ring
  rw [he,abs_mul,abs_mul,abs_of_pos two_pos]
  apply mul_le_of_le_one_right (by positivity)
  rw [abs_div,abs_of_pos (by positivity : 0 < (1+x^2)*(1+y^2)),div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith only [sq_nonneg (x-y),sq_nonneg (x+y),sq_nonneg x,sq_nonneg y,
    sq_nonneg (x*y)]

theorem estimates (h : Tail.Point s y) :
    |Pivot.re s y - y/s| ≤ 13*s ∧ 3/10 ≤ Pivot.mag s y ∧
    |Pivot.mag s y - (1+(y/s)^2)| ≤ 132*s := by
  have hs := h.pos
  obtain ⟨hp,ha,hb⟩ := Tail.decline hs h.box.1
  have he : y^2/(2*s) ≤ 25/2*s := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ h.box.1 h.box.2 2]
  have hv := Tail.arc_weight h
  have hf := Tail.square_loss (u:=10) (a:=25/2*s) hp h.slope.1
    (by linarith only [ha,h.slope.2]) (by rw [abs_le]; constructor <;> linarith only [hs,ha,hb,he])
  refine ⟨?_,?_,?_⟩
  · rw [Pivot.re,abs_le]
    constructor <;> linarith only [hs,ha,hb,he,mul_le_mul_of_nonneg_left hv.1 hs.le,
      mul_le_mul_of_nonneg_left hv.2 hs.le,mul_le_mul_of_nonneg_left h.small hs.le]
  · rw [Pivot.mag]
    linarith only [sq_nonneg (Pivot.slope s y),h.small,hv.1]
  rw [Pivot.mag,abs_le]
  constructor <;> linarith only [(abs_le.mp hf).1,(abs_le.mp hf).2,hv.1,hv.2,hs]

theorem flux_approx (h : Tail.Point s y) :
    |Pivot.fluxPart s y - mellinC (y/s)| ≤ 600*s := by
  obtain ⟨ha,hb,hc⟩ := estimates h
  have hp : 0 < Pivot.mag s y := by linarith only [hb]
  have he : mellinC (y/s)*(1+(y/s)^2) = 2*(y/s) :=
    div_mul_cancel₀ _ (by positivity)
  have hh := mul_le_mul (c_bound (y/s)) hc (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at hh
  rw [Pivot.fluxPart,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hb h.pos.le,he,h.pos,
    (abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hh).1,(abs_le.mp hh).2]

end
end VortexM2.Bridge
