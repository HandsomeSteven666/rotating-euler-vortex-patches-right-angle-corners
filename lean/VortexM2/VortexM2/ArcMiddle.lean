import VortexM2.ArcRatio

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

theorem square_loss {D e : ℝ} (hD : 0 < D) (hs : 0 < s)
    (he : e ≤ 6/5*d^2) (hz : 96/100*s^2*d^2 ≤ z^2) :
    2*D*e ≤ D^2*(3/2*d^2/s^2)+z^2 := by
  rw [← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ (sq_pos_of_pos hs)]
  linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg s),
    mul_le_mul_of_nonneg_left he (mul_nonneg hD.le (sq_nonneg s)),
    mul_nonneg (sq_nonneg (D-4/5*s^2)) (sq_nonneg d)]

theorem middle_raw (hc : Shape c) (hd : d ∈ Inner) (hs : Regular d s)
    (hl : 2*d < s) (hu : s ≤ 3/10) :
    194/100*d/s - 3/2*d^2/s^2 ≤ Tip.delta d (graph c 0 d) s (graph c 0 s) := by
  obtain ⟨hy,ha,hr⟩ := narrow hc hs.1 hu
  have h0 := hd.1
  have hp := hs.1.1
  have hn := (pos (t := graph c 0 d) (y := graph c 0 s) hd hs).1
  have he : Tip.err d (graph c 0 d) (graph c 0 s) ≤ 6/5*d^2 := by
    linarith only [cost hc hd (by norm_num) ha,sq_nonneg d]
  have ht := (target hc hd).1
  have hg : Tip.err d (graph c 0 d) (graph c 0 s) ≤ graph c 0 s*graph c 0 d := by
    linarith only [he,mul_le_mul hy ht (by positivity) (box hc hs.1).1,
      mul_le_mul_of_nonneg_right hl.le h0.le,sq_nonneg d]
  have h := gap hd hs (box hc hs.1).1 (box hc (phase hd)).1 hg
  have h' := leading hc hd hp (box hc hs.1).1 hr
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  linarith only [h,mul_le_mul_of_nonneg_left h' hn.le,
    square_loss hn hp he (sin_product hd hp hu)]

def middle (d s : ℝ) := 194/100*d*s⁻¹ - 3/2*d^2*(s^2)⁻¹ - 147/100*d

theorem middle_le (hm : 3 ≤ m) (hc : Shape c) (hd : d ∈ Inner) (hs : Regular d s)
    (hl : 2*d < s) (hu : s ≤ 3/10) :
    middle d s ≤ weight m (graph c 0 s)*Tip.delta d (graph c 0 d) s (graph c 0 s) := by
  have hp := hs.1.1
  have h0 := hd.1
  have h := middle_raw hc hd hs hl hu
  have hw := raw_weight hm hc hs.1
  have he : s*(d/s) = d := mul_div_cancel₀ d hp.ne'
  unfold middle
  rw [← div_eq_mul_inv,← div_eq_mul_inv,mul_div_assoc,mul_div_assoc]
  rw [mul_div_assoc,mul_div_assoc] at h
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ weight m (graph c 0 s) from (Real.exp_pos _).le),
    mul_le_mul_of_nonneg_right hw.1 (show 0 ≤ d^2/s^2 by positivity),
    mul_le_mul_of_nonneg_right hw.2 (div_pos h0 hp).le,he,h0]

end
end VortexM2.Arc
