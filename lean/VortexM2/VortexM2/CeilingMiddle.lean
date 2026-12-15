import VortexM2.CeilingGap

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

theorem square_loss {D e : ℝ} (hD : 0 < D) (hs : 0 < s) (hd : d ∈ Zone)
    (he : e ≤ 113/100*old d*d) (hz : 96/100*s^2*d^2 ≤ z^2) :
    2*D*e ≤ D^2*(18/10*old d*d/s^2)+z^2 := by
  have hp := hd.1
  have ht := (old_bounds (phase hd)).1.1
  have h : 715/1000*s^2*old d*d ≤ z^2 := by
    linarith only [hz,mul_le_mul_of_nonneg_right (zone_box hd).2
      (by positivity : 0 ≤ s^2*d),sq_nonneg (s*d)]
  rw [← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ (sq_pos_of_pos hs)]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg s),
    mul_le_mul_of_nonneg_left he (mul_nonneg hD.le (sq_nonneg s)),
    mul_nonneg (sq_nonneg (D-63/100*s^2)) (mul_pos ht hp).le,
    show 0 ≤ D*s^2*old d*d by positivity,show 0 ≤ s^4*old d*d by positivity]

theorem middle_raw (hd : d ∈ Zone) (hs : Regular d s) (hl : 2*d < s) (hu : s ≤ 1/4) :
    159/100*old d/s-18/10*old d*d/s^2 ≤ Tip.delta d (old d) s (old s) := by
  have hp := hs.1.1
  have ht := (old_bounds (phase hd)).1.1
  have hy := (source_box (s := s) ⟨hp,hu⟩).1
  have he := loss_bound hd (s := s) ⟨hp,hu⟩
  have hg : Tip.err d (old d) (old s) ≤ old s*old d := by
    linarith only [he,mul_le_mul_of_nonneg_right
      (show 113/100*d ≤ old s by linarith [hd.1]) ht.le]
  have h := surplus hd hs (Corner.size hs.1).1 ht.le hg
  have h' : kernelN s (old s)*(159/100*old d/s) ≤ 2*old s*old d := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right (narrow (s := s) ⟨hp,hu⟩).2 ht.le]
  have hn := rate_den hs.1 (old s)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  linarith only [h,mul_le_mul_of_nonneg_left h' hn.le,
    square_loss hn hp hd he (sin_product hd hp (by linarith))]

def middle (d s : ℝ) := 159/100*old d*s⁻¹ - 18/10*old d*d*(s^2)⁻¹ - 295/100*old d

theorem middle_le (hd : d ∈ Zone) (hs : Regular d s) (hl : 2*d < s) (hu : s ≤ 1/4) :
    middle d s ≤ weight 2 (old s)*Tip.delta d (old d) s (old s) := by
  have hp := hs.1.1
  have h0 := hd.1
  have ht := (old_bounds (phase hd)).1.1
  have h := middle_raw hd hs hl hu
  have hw : 1-185/100*s ≤ weight 2 (old s) := by
    rw [weight_two]
    linarith only [Real.add_one_le_exp (-(old s)),(source_box (s := s) ⟨hp,hu⟩).2]
  have he : s*(old d/s) = old d := mul_div_cancel₀ _ hp.ne'
  unfold middle
  rw [← div_eq_mul_inv,← div_eq_mul_inv,mul_div_assoc]
  rw [mul_div_assoc (159/100)] at h
  linarith only [mul_le_mul_of_nonneg_left h (Vertical.wpos 2 (old s)).le,
    mul_le_mul_of_nonneg_right (weight_le 2 (Corner.size hs.1).1)
      (show 0 ≤ 18/10*old d*d/s^2 by positivity),
    mul_le_mul_of_nonneg_right hw (div_pos ht hp).le,he,ht]

end
end VortexM2.Ceiling
