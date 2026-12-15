import VortexM2.TailSquares

open Set MeasureTheory Filter
namespace VortexM2.Tail
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem third (h : Point d t) :
    |2*(Pivot.slope d (t/3))^2*(Pivot.decay (t/3)+1/2) - (t/d)^2/3| ≤ 40*d := by
  have hd := h.pos
  have ht : 0 ≤ t/3 := by linarith [h.box.1]
  have hl : t/3/d ≤ 2 := by
    rw [div_le_iff₀ hd]
    linarith only [h.box.2,hd]
  obtain ⟨hp,ha,hb⟩ := decline hd ht
  have he : (t/3)^2/(2*d) ≤ 2*d := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ ht (show t/3 ≤ 2*d by linarith [h.box.2]) 2]
  have hv := square_loss (u:=4) (a:=2*d) hp (div_nonneg ht hd.le)
    (by linarith only [ha,hl]) (by rw [abs_le]; constructor <;> linarith only [hd,ha,hb,he])
  rw [show t/3/d = t/d/3 by ring] at hv
  have hw : 1 - 2*d ≤ Pivot.decay (t/3) := by
    unfold Pivot.decay
    linarith only [Real.add_one_le_exp (-(t/3)),h.box.2,hd]
  have hs : (Pivot.slope d (t/3))^2 ≤ 4 :=
    (pow_le_pow_left₀ hp (ha.trans hl) 2).trans_eq (by norm_num)
  have hu := mul_le_mul_of_nonneg_left (decay_le ht) (sq_nonneg (Pivot.slope d (t/3)))
  have hk := mul_le_mul_of_nonneg_left hw (sq_nonneg (Pivot.slope d (t/3)))
  rw [abs_le]
  constructor <;> linarith only [hu,hk,mul_le_mul_of_nonneg_left hs hd.le,
    (abs_le.mp hv).1,(abs_le.mp hv).2,hd]

theorem coeff_le (hm : m = 2 ∨ m = 3) (h : Point d t) : |coeff m d t - rate m| ≤ 110*d := by
  have ha := arc_weight h
  rcases hm with rfl|rfl
  · norm_num [coeff,rate,Pivot.gap,abs_le]
    constructor <;> linarith only [ha.1,ha.2,h.pos]
  have hb := abs_le.mp (third h)
  have hc := abs_le.mp (sqPart_le h)
  norm_num [coeff,rate,Pivot.gap,abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,h.pos]

end
end VortexM2.Tail
