import VortexM2.ArcLocal

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

def near (d s : ℝ) :=
  4*(Real.log s - Real.log (2*d)) - 1996/1000*(Real.log (s-d) - Real.log d)
    + 228/100 - (3/5/d^2)*s^2 + (17/100/d)*s

theorem near_le (hm : 3 ≤ m) (hc : Shape c) (hd : d ∈ Inner) (hs : Regular d s)
    (hu : s ≤ 2*d) :
    near d s ≤ weight m (graph c 0 s)*Tip.delta d (graph c 0 d) s (graph c 0 s) := by
  have hp := hd.1
  have hq := hs.1.1
  have hi := local_cosh hc hd hs hu
  have ha := local_N hc (show s ∈ Ioc 0 (1/100) from ⟨hq,by linarith [hd.2]⟩)
  have hb := local_P hd hs hi
  have he := local_Q hd hs hi
  have hδ : 4*(Real.log s - Real.log (2*d)) - 2*(Real.log (s-d) - Real.log d)
      + 229/100 - (3/5)*(s/d)^2 + 18/100*(s/d) ≤ Tip.delta d (graph c 0 d) s (graph c 0 s) := by
    rw [Real.log_mul (by norm_num) hp.ne',Tip.delta,kernelW]
    linarith only [ha,hb,he,Real.log_two_gt_d9,sq_nonneg (s/d)]
  have h1 := sub_nonpos.mpr (Real.log_le_log hq hu)
  have h2 : Real.log (s-d)-Real.log d ≤ 0 := by
    rw [← Real.log_abs (s-d)]
    exact sub_nonpos.mpr (Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hs.2.1))
      (abs_le.mpr ⟨by linarith,by linarith⟩))
  have hw := raw_weight hm hc hs.1
  have hl : 998/1000 ≤ weight m (graph c 0 s) := by linarith only [hw.2,hu,hd.2]
  have hx : 0 ≤ weight m (graph c 0 s) := (Real.exp_pos _).le
  unfold near
  rw [show 3/5/d^2*s^2 = 3/5*(s/d)^2 by rw [div_pow]; ring,
    show 17/100/d*s = 17/100*(s/d) by ring]
  linarith only [mul_le_mul_of_nonneg_left hδ hx,
    mul_le_mul_of_nonpos_right hw.1 h1,mul_le_mul_of_nonpos_right hl h2,hl,
    mul_le_mul_of_nonneg_right hw.1 (sq_nonneg (s/d)),
    mul_le_mul_of_nonneg_right hl (div_pos hq hp).le,(div_pos hq hp).le]

end
end VortexM2.Arc
