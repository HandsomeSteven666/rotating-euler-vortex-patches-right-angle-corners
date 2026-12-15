import VortexM2.SpanJoint

open Set MeasureTheory Filter
namespace VortexM2.Span
noncomputable section
open Sector Axis
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem tighter (h : Target d t) (g : Source m s y) (hs : Regular d s)
    (hx : s ≤ 2*d) (hy : y ≤ 11/10*s) :
    -(9/20 + 4*(Real.log (max s d)-Real.log s)) ≤ kernelW d t s y := by
  have hc := close h g hs hx hy
  have ha := hc.hs
  have hb := hc.hp
  have hu : 0 < kernelDminus d t s y :=
    (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hc.ne))).trans_le hc.dm.1
  have hv : 0 < kernelDplus d t s y := (show 0 < 49/100*(s+d)^2 by positivity).trans_le hc.dp.1
  have he := Real.log_le_log (mul_pos hu hv) (joint h g hs hx hy)
  rw [Real.log_mul hu.ne' hv.ne',Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at he
  have hn := Real.log_le_log (by positivity) hc.num.1
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hn
  have hl : Real.log (3/2) ≤ 9/20 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have h0 := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 9/20) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at h0
    linarith
  push_cast at hn he
  rw [kernelW]
  linarith only [hn,he,h.pos,hl]

theorem refund (hm : 2 ≤ m) (h : Target d t) (g : Source m s y)
    (hx : s ≤ 2*d) (hy : y ≤ 11/10*s) :
    17/10*d ≤ s*(2*height m t*kernelU s y) ∧
    s*(2*height m t*kernelU s y) ≤ 12/5*d := by
  have hd := h.arg.1
  have hs := g.angle.1
  have h0 : s ≤ 1/100 := by linarith only [hx,h.arg.2]
  have hu : kernelN s y ≤ 111/100*s^2 := by
    have he := (small_N hs.ne' (by rwa [abs_of_pos hs]) (v:=y)
      (by rw [abs_of_nonneg g.pos]; linarith only [hy,h0])).2
    linarith only [he,pow_le_pow_left₀ g.pos hy 2,sq_nonneg s]
  have hl : 89/100 ≤ s*kernelU s y := by
    rw [kernelU,mul_add,mul_one,← mul_div_assoc]
    refine le_trans ?_ (le_add_of_nonneg_left hs.le)
    rw [le_div_iff₀ g.npos]
    linarith only [mul_le_mul_of_nonneg_left ((g.short h0).trans (Real.self_le_sinh_iff.mpr g.pos))
      hs.le,hu,sq_nonneg s]
  have ht : 98/100*d ≤ height m t := by
    linarith only [pow_le_pow_left₀ h.pos h.ht.2 2,(height_gap hm h.pos).2,h.ht.1,
      mul_le_mul_of_nonneg_right h.arg.2 hd.le,hd]
  have ht' := (sub_nonneg.mp (height_gap hm h.pos).1).trans h.ht.2
  have hp : 0 ≤ height m t := (show 0 ≤ 98/100*d by positivity).trans ht
  constructor
  · linarith only [mul_le_mul ht hl (by norm_num) hp,hd]
  linarith only [mul_le_mul ht' (flux_near ⟨hs,h0⟩ g.npos g.pos)
    (show 0 ≤ s*kernelU s y by linarith only [hl]) (by positivity),hd]

end
end VortexM2.Span
