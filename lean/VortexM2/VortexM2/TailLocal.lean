import VortexM2.TailPole

open Set MeasureTheory Filter
namespace VortexM2.Tail
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

structure Point (d t : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1/10
  box : t ∈ Icc 0 (5*d)

theorem Point.slope (h : Point d t) : t/d ∈ Icc (0:ℝ) 5 :=
  ⟨div_nonneg h.box.1 h.pos.le,(div_le_iff₀ h.pos).mpr h.box.2⟩

theorem decay_le (ht : 0 ≤ t) : Pivot.decay t ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)

theorem decline (hd : 0 < d) (ht : 0 ≤ t) :
    0 ≤ Pivot.slope d t ∧ Pivot.slope d t ≤ t/d ∧ t/d - t^2/(2*d) ≤ Pivot.slope d t := by
  rw [Pivot.slope,Pivot.decay]
  have ha := height_minus_correction_le_quad ht
  have hb := correctionH_le_height t
  rw [correctionH] at ha hb
  refine ⟨div_nonneg (sub_nonneg.mpr (decay_le ht)) hd.le,
    div_le_div_of_nonneg_right hb hd.le,?_⟩
  rw [show t^2/(2*d)=t^2/2/d by ring,← sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [ha]) hd.le

theorem arc (hd : 0 < d) (hu : d ≤ 1/10) :
    d-d^2 ≤ Real.sin d ∧ 1/2-d ≤ Pivot.cusp d ∧ Pivot.cusp d ≤ 1/2 := by
  have hl := sin_cubic_lower hd.le
  have hm : d-d^2 ≤ Real.sin d := by
    linarith only [hl,mul_le_mul_of_nonneg_right hu (sq_nonneg d),sq_nonneg d]
  have hp : 0 ≤ d-d^2 := by linarith only [mul_le_mul_of_nonneg_left hu hd.le,hd]
  rw [Pivot.cusp,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  refine ⟨hm,?_,by linarith only [one_sub_cos_le_quad d]⟩
  linarith only [sq_nonneg (1-Real.cos d),Real.sin_sq_add_cos_sq d,
    pow_le_pow_left₀ hp hm 2,sq_nonneg (d^2)]

theorem arc_weight (h : Point d t) :
    1-7*d ≤ 2*Pivot.decay t*Pivot.cusp d ∧ 2*Pivot.decay t*Pivot.cusp d ≤ 1 := by
  have ht := h.box.1
  have hh := (arc h.pos h.small).2
  have hl : 1-5*d ≤ Pivot.decay t := by
    unfold Pivot.decay
    linarith only [Real.add_one_le_exp (-t),h.box.2]
  have hp := Pivot.decay_pos t
  constructor
  · linarith only [mul_le_mul hl hh.1 (by linarith [h.small]) hp.le,sq_nonneg d]
  linarith only [mul_le_mul (decay_le ht) hh.2 (by linarith [hh.1,h.small]) zero_le_one]

end
end VortexM2.Tail
