import VortexM2.LongArcNear

open Set MeasureTheory Filter
namespace VortexM2.LongArc
open Sector Low
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {c : List ℚ}

theorem second (hc : Arc.Shape c) (hd : d ∈ Domain) (hs : Regular d s) (hu : s ≤ 2*d) :
    Real.log (kernelDplus d (graph c 0 d) s (graph c 0 s)) ≤
      2*Real.log d+38/100+1/2*(s/d)^2-1/6*(s/d) := by
  have hp := hd.1
  have h := Arc.lip hc hs.1 (Ceiling.phase hd)
  have hx : |s-d| ≤ d := abs_le.mpr ⟨by linarith [hs.1.1],by linarith⟩
  have hv := Tip.cosh_small ⟨abs_nonneg _,
    show |graph c 0 d-graph c 0 s| ≤ 1/50 by linarith [hd.2]⟩
  rw [Real.cosh_abs,sq_abs] at hv
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,sq_abs] at hh
  have he : kernelDplus d (graph c 0 d) s (graph c 0 s) ≤
      12/10*(s-d)^2+2*s*d := by
    unfold kernelDplus
    linarith only [hv,hh,one_sub_cos_le_quad (s+d),sq_nonneg (s-d)]
  have hy := (Ceiling.pos (t := graph c 0 d) (y := graph c 0 s) hd hs).2.2
  have ht := Tip.tangent hy (show 0 < 12/5*d^2 by positivity)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at ht
  norm_num at ht
  have ha : Real.log (12/5) ≤ 88/100 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    have h' := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 88/100) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at h'
    linarith
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  have h1 : d^2 * (s/d)^2 = s^2 := by rw [← mul_pow,mul_div_cancel₀ s hp.ne']
  have h2 : d^2 * (s/d) = s*d := by field_simp; ring
  linarith only [ht,he,h1,h2,mul_le_mul_of_nonneg_left ha (sq_nonneg d)]

def cusp (b d s : ℝ) :=
  4*(Real.log s-Real.log (2*d))-1968/1000*(Real.log (s-d)-Real.log d)
    +984/1000*(238/100-b)-(1/2/d^2)*s^2+(164/1000/d)*s

theorem cusp_le (hm : 3 ≤ m) (hc : Arc.Shape c) (hb : b ≤ 1) (h : Peak c b)
    (hd : d ∈ Domain) (hs : Regular d s) (hu : s ≤ 2*d) :
    cusp b d s ≤ weight m (graph c 0 s)*Tip.delta d (graph c 0 d) s (graph c 0 s) := by
  have hp := hd.1
  have hq := hs.1.1
  have ha := local_N hc (show s ∈ Ioc 0 (1/50) from ⟨hq,by linarith [hd.2]⟩)
  have hδ : 4*(Real.log s - Real.log (2*d)) - 2*(Real.log (s-d) - Real.log d)
      + (238/100-b) - 1/2*(s/d)^2 + 1/6*(s/d) ≤
        Tip.delta d (graph c 0 d) s (graph c 0 s) := by
    rw [Real.log_mul (by norm_num) hp.ne',Tip.delta,kernelW]
    linarith only [ha,h d hd s hs hu,second hc hd hs hu,Real.log_two_gt_d9]
  have h1 := sub_nonpos.mpr (Real.log_le_log hq hu)
  have h2 : Real.log (s-d)-Real.log d ≤ 0 := by
    rw [← Real.log_abs (s-d)]
    exact sub_nonpos.mpr (Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hs.2.1))
      (abs_le.mpr ⟨by linarith,by linarith⟩))
  have hw := Arc.raw_weight hm hc hs.1
  have hl : 984/1000 ≤ weight m (graph c 0 s) := by linarith only [hw.2,hu,hd.2]
  unfold cusp
  rw [show 1/2/d^2*s^2 = 1/2*(s/d)^2 by rw [div_pow]; ring,
    show 164/1000/d*s = 164/1000*(s/d) by ring]
  linarith only [mul_le_mul_of_nonneg_left hδ (Vertical.wpos m (graph c 0 s)).le,
    mul_le_mul_of_nonpos_right hw.1 h1,mul_le_mul_of_nonpos_right hl h2,
    mul_le_mul_of_nonneg_right hl (show 0 ≤ 238/100-b by linarith),
    mul_le_mul_of_nonneg_right hw.1 (sq_nonneg (s/d)),
    mul_le_mul_of_nonneg_right hl (div_pos hq hp).le]

end
end VortexM2.LongArc
