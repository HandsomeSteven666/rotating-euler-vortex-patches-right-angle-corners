import VortexM2.LongArcFour

open Set MeasureTheory Filter
namespace VortexM2.LongArc
open Sector Low
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {c : List ℚ}

open Arc

theorem target (hc : Shape c) (hd : d ∈ Domain) :
    998/1000*d ≤ graph c 0 d ∧ graph c 0 d ≤ 1131/1000*d :=
  ⟨short hc ⟨hd.1,by linarith [hd.2]⟩,(box hc (Ceiling.phase hd)).2.2.2⟩

theorem height_cost (hc : Shape c) (hd : d ∈ Domain) :
    Real.cosh (graph c 0 d)-1 ≤ 641/1000*d^2 := by
  have h0 := hd.1
  have hu := (target hc hd).2
  have hy := (box hc (Ceiling.phase hd)).1
  have h := Tip.cosh_small ⟨hy,show graph c 0 d ≤ 1/50 by linarith only [hu,hd.2]⟩
  linarith only [h,pow_le_pow_left₀ hy hu 2,sq_nonneg d]

theorem cost (hc : Shape c) (hd : d ∈ Domain) {M : ℝ} (ha : 0 ≤ M)
    (hy : Real.cosh y ≤ M) :
    Tip.err d (graph c 0 d) y ≤ (M*(641/1000)+1/2)*d^2 := by
  unfold Tip.err
  linarith only [one_sub_cos_le_quad d,mul_le_mul_of_nonneg_right hy
    (sub_nonneg.mpr (Real.one_le_cosh (graph c 0 d))),
    mul_le_mul_of_nonneg_left (height_cost hc hd) ha]

theorem middle_raw (hc : Shape c) (hd : d ∈ Domain) (hs : Regular d s)
    (hl : 2*d < s) (hu : s ≤ 3/10) :
    194/100*d/s - 3/2*d^2/s^2 ≤ Tip.delta d (graph c 0 d) s (graph c 0 s) := by
  obtain ⟨hy,ha,hr⟩ := narrow hc hs.1 hu
  have h0 := hd.1
  have hp := hs.1.1
  have hn := (Ceiling.pos (t := graph c 0 d) (y := graph c 0 s) hd hs).1
  have he : Tip.err d (graph c 0 d) (graph c 0 s) ≤ 6/5*d^2 := by
    linarith only [cost hc hd (by norm_num) ha,sq_nonneg d]
  have ht := (target hc hd).1
  have hg : Tip.err d (graph c 0 d) (graph c 0 s) ≤ graph c 0 s*graph c 0 d := by
    linarith only [he,mul_le_mul hy ht (by positivity) (box hc hs.1).1,
      mul_le_mul_of_nonneg_right hl.le h0.le,sq_nonneg d]
  have h := Ceiling.surplus hd hs (box hc hs.1).1 (box hc (Ceiling.phase hd)).1 hg
  have h' : kernelN s (graph c 0 s)*(194/100*d/s) ≤ 2*graph c 0 s*graph c 0 d := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hr h0.le,mul_le_mul_of_nonneg_left ht
      (mul_nonneg (box hc hs.1).1 hp.le)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  linarith only [h,mul_le_mul_of_nonneg_left h' hn.le,
    square_loss hn hp he (Ceiling.sin_product hd hp hu)]

theorem middle_le (hm : 3 ≤ m) (hc : Shape c) (hd : d ∈ Domain) (hs : Regular d s)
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
end VortexM2.LongArc
