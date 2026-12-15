import VortexM2.LongArcQuartic
import VortexM2.LongArcMiddle

open Set MeasureTheory Filter
namespace VortexM2.LongArc
open Sector Low
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {c : List ℚ}

theorem shift (hd : d ∈ Domain) (hs : Regular d s) (ht : 0 ≤ t) (hy : 0 ≤ y) :
    2*Real.sinh y*t - 2*Tip.err d t y ≤ kernelN s y * Tip.delta d t s y := by
  obtain ⟨hn,hp,hq⟩ := Ceiling.pos (t := t) (y := y) hd hs
  have h : kernelDminus d t s y + kernelDplus d t s y ≤
      2*(kernelN s y+Tip.err d t y-Real.sinh y*t) := by
    have hh : t ≤ Real.sinh t := by linarith only [Flow.hyper ht,pow_nonneg ht 3]
    unfold kernelDminus kernelDplus kernelN Tip.err
    rw [Real.cosh_sub,Real.cos_add,Real.cos_sub]
    linarith only [mul_nonneg (sub_nonneg.mpr (Real.cos_le_one s))
      (sub_nonneg.mpr (Real.cos_le_one d)),mul_le_mul_of_nonneg_left hh
        (Real.sinh_nonneg_iff.mpr hy)]
  unfold Tip.delta kernelW
  linarith only [h,Tip.tangent hp hn,Tip.tangent hq hn]

theorem charge (hc : Arc.Shape c) (hd : d ∈ Domain) (hs : s ∈ Ioc 0 Real.pi) :
    2*Tip.err d (graph c 0 d) (graph c 0 s) ≤
      kernelN s (graph c 0 s)*(75/10*d^2/s^2 + 129/100*d^2) := by
  let y := graph c 0 s
  have hp := hs.1
  have hn := Ceiling.rate_den hs y
  have hy : 46/100*s ≤ y := (Arc.box hc hs).2.2.1
  have hh : 305/1000*s^2 ≤ kernelN s y := by
    have he := kernelN_ge_sq_div_five (v := 0) (show |s| ≤ Real.pi by
      rw [abs_of_pos hp];exact hs.2)
    rw [kernelN,Real.cosh_zero] at he
    unfold kernelN
    linarith only [Wedge.cosh_low y,pow_le_pow_left₀ (by positivity) hy 2,he,sq_nonneg s]
  have h1 : Real.cosh y ≤ kernelN s y + 1 := by
    unfold kernelN
    linarith only [Real.cos_le_one s]
  have hc' := mul_le_mul h1 (height_cost hc hd) (sub_nonneg.mpr (Real.one_le_cosh _))
    (by linarith only [hn])
  have hb : 2282/1000*d^2 ≤ kernelN s y*(75/10*d^2/s^2) := by
    rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hp)]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg d),sq_nonneg (s*d)]
  unfold Tip.err
  linarith only [hc',hb,one_sub_cos_le_quad d,mul_nonneg hn.le (sq_nonneg d)]

theorem far_raw (hc : Arc.Shape c) (hd : d ∈ Domain) (hs : Regular d s) :
    195/100*d/s-(75/10*d^2/s^2 + 129/100*d^2) ≤
      Tip.delta d (graph c 0 d) s (graph c 0 s) := by
  have ht := (Arc.box hc (Ceiling.phase hd)).1
  have hy := (Arc.box hc hs.1).1
  have hn := Ceiling.rate_den hs.1 (graph c 0 s)
  have hu : kernelN s (graph c 0 s)*(195/100*d/s) ≤ 2*Real.sinh (graph c 0 s)*graph c 0 d := by
    rw [← mul_div_assoc,div_le_iff₀ hs.1.1]
    linarith only [mul_le_mul_of_nonneg_right (leading hc hs.1) hd.1.le,
      mul_le_mul_of_nonneg_right (target hc hd).1
        (mul_nonneg (Real.sinh_nonneg_iff.mpr hy) hs.1.1.le),mul_pos hn hd.1]
  apply le_of_mul_le_mul_left _ hn
  linarith only [shift hd hs ht hy,hu,charge hc hd hs.1]

end
end VortexM2.LongArc
