import VortexM2.TailLocal
import VortexM2.TailPoint

open Set MeasureTheory Filter
namespace VortexM2.Tail
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem square_loss (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x+y ≤ u) (he : |x-y| ≤ a) :
    |x^2-y^2| ≤ u*a := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hx hy)]
  exact mul_le_mul hu he (abs_nonneg _) ((add_nonneg hx hy).trans hu)

theorem real_square (h : Point d t) : |(Pivot.re d t)^2 - (t/d)^2| ≤ 143*d := by
  have hd := h.pos
  obtain ⟨hp,ha,hb⟩ := decline hd h.box.1
  have he : t^2/(2*d) ≤ 25/2*d := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ h.box.1 h.box.2 2]
  have hv := arc_weight h
  have hc := mul_le_mul_of_nonneg_left hv.1 hd.le
  have hu := mul_le_mul_of_nonneg_left hv.2 hd.le
  have hl : 0 ≤ Pivot.re d t := by
    rw [Pivot.re]
    linarith only [hp,hc,mul_le_mul_of_nonneg_left h.small hd.le,hd]
  refine (square_loss (u:=11) (a:=13*d) hl h.slope.1 ?_ ?_).trans_eq (by ring)
  · rw [Pivot.re]
    linarith only [ha,hu,h.slope.2,h.small]
  rw [Pivot.re,abs_le]
  constructor <;> linarith only [ha,hb,he,hc,hu,mul_le_mul_of_nonneg_left h.small hd.le,hd]

theorem imag_square (h : Point d t) : |(Pivot.im d t)^2 - 1| ≤ 12*d := by
  have hd := h.pos
  have hl : 1-5*d ≤ Pivot.decay t := by
    unfold Pivot.decay
    linarith only [Real.add_one_le_exp (-t),h.box.2]
  have hi : 1-d ≤ Real.sin d/d := by
    rw [le_div_iff₀ hd]
    linarith only [(arc hd h.small).1]
  have he : 1-6*d ≤ Pivot.im d t := by
    unfold Pivot.im
    linarith only [mul_le_mul hl hi (by linarith [h.small]) (Pivot.decay_pos t).le,sq_nonneg d]
  have hu : Pivot.im d t ≤ 1 :=
    (mul_le_mul (decay_le h.box.1) ((div_le_one hd).mpr (Real.sin_le hd.le))
      (by linarith [hi,h.small]) zero_le_one).trans_eq (one_mul 1)
  have hh := square_loss (x:=Pivot.im d t) (y:=1) (u:=2) (a:=6*d)
    (by linarith [he,h.small]) zero_le_one (by linarith) (by rw [abs_le];constructor <;> linarith)
  rw [one_pow] at hh
  linarith only [hh]

theorem sqPart_le (h : Point d t) : |sqPart d t - ((t/d)^2-1)| ≤ 160*d := by
  rw [sqPart,abs_le]
  have ha := abs_le.mp (real_square h)
  have hb := abs_le.mp (imag_square h)
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,h.pos]

end
end VortexM2.Tail
