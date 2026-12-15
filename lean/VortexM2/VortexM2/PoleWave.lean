import VortexM2.PoleCross
import VortexM2.PoleWeight

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem cos4 (hx : 0 ≤ x) : Real.cos x ≤ 1-x^2/2+x^4/24 := by
  have h := Edge.growth (f := Real.cos) (g := fun t => 1-t^2/2+t^4/24) hx (by
    intro t ht
    refine ⟨_,_,Real.hasDerivAt_cos _,(((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
      ((hasDerivAt_pow 4 t).div_const 24),?_⟩
    norm_num
    linarith only [sin_cubic_lower ht.1])
  norm_num at h
  linarith only [h]

theorem log_tan (hx : x ∈ Ioc 0 (Real.pi/4)) :
    Real.log x + x^2/3 ≤ Real.log (Real.sin x) - Real.log (Real.cos x) := by
  have hp := hx.1
  have hq : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],by linarith [hx.2,Real.pi_pos]⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [hx.2,Real.pi_pos])
  have hu : x^2 ≤ 1 := by
    linarith only [pow_le_pow_left₀ hp.le (hx.2.trans
      (show Real.pi/4 ≤ 1 by linarith [Real.pi_lt_d2])) 2]
  let a := 1-x^2/6
  let b := 1-x^2/2+x^4/24
  have hb : 0 < b := hq.trans_le (cos4 hp.le)
  have hl : b ≤ a := by
    unfold a b
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg x),sq_nonneg x]
  have he : x^2/3 ≤ Real.log a-Real.log b := by
    apply le_of_mul_le_mul_left _ (show 0 < a+b by linarith)
    apply le_trans _ (Edge.mean hb hl).1
    unfold a b
    linarith only [mul_le_mul_of_nonneg_right hu (pow_nonneg hp.le 4),pow_nonneg hp.le 4]
  have ha : 0 < a := hb.trans_le hl
  have hi : x*a ≤ Real.sin x := by unfold a; linarith only [sin_cubic_lower hp.le]
  have hh := Real.log_le_log (mul_pos hp ha) hi
  rw [Real.log_mul hp.ne' ha.ne'] at hh
  linarith only [hh,he,Real.log_le_log hq (cos4 hp.le)]

theorem wave_pi (s : ℝ) :
    turn 0 Real.pi s =
    2*Real.log (1-Real.cos s)-2*Real.log (1+Real.cos s) := by
  simp only [turn,kernelN,Real.cosh_zero,Real.cos_add_pi,Real.cos_sub_pi,sub_neg_eq_add]
  ring

theorem reflect (s : ℝ) : turn 0 Real.pi (Real.pi-s) = -turn 0 Real.pi s := by
  rw [wave_pi,wave_pi,Real.cos_pi_sub,sub_neg_eq_add,← sub_eq_add_neg]
  ring

theorem wave_lo (hs : s ∈ Ioc 0 (Real.pi/2)) :
    4*(Real.log (s/2)+(s/2)^2/3) ≤ turn 0 Real.pi s := by
  have hh : s/2 ∈ Ioc 0 (Real.pi/4) := ⟨half_pos hs.1,by linarith [hs.2]⟩
  have hc : 0 < Real.cos (s/2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos,hs.1],by linarith [hs.2,Real.pi_pos]⟩
  have hp := Real.sin_pos_of_pos_of_lt_pi hh.1 (by linarith [hh.2,Real.pi_pos])
  have he : 1+Real.cos s = 2*Real.cos (s/2)^2 := by
    have h := Real.cos_two_mul (s/2)
    rw [show 2*(s/2)=s by ring] at h
    linarith
  have hu : 1-Real.cos s = 2*Real.sin (s/2)^2 := gap_eq s
  rw [wave_pi,he,hu,Real.log_mul (by norm_num) (pow_pos hp 2).ne',
    Real.log_mul (by norm_num) (pow_pos hc 2).ne',Real.log_pow,Real.log_pow]
  push_cast
  linarith only [log_tan hh]

end
end VortexM2.Pole
