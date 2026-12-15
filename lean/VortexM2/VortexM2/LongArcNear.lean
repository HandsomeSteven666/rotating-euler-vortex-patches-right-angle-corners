import VortexM2.LongArcMiddle

open Set MeasureTheory Filter
namespace VortexM2.LongArc
open Sector Low
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {c : List ℚ}

theorem local_N (hc : Arc.Shape c) (hs : s ∈ Ioc 0 (1/50)) :
    2*Real.log s-6/1000 ≤ Real.log (kernelN s (graph c 0 s)) := by
  have hp := hs.1
  have h1 : 4999/10000*s ≤ Real.sin (s/2) := by
    linarith only [sin_cubic_lower (half_pos hp).le,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hs.2 2) hp.le,hp]
  have hx : 996/1000*s ≤ graph c 0 s := by
    have hu : s ∈ Ioc 0 Real.pi := ⟨hp,by linarith [hs.2,Real.pi_gt_three]⟩
    have hz := centerZ_range hp hu.2
    have he := hc.tip (centerZ s) ⟨hz.1.le,by linarith [Ceiling.z5 hs]⟩
    have ha := Wall.qfrac hp.le (r := 9965/10000) (by linarith [hs.2,Real.pi_gt_three])
    rw [Arc.value c ⟨hp.le,hu.2⟩]
    linarith only [mul_le_mul ha he (by norm_num) (by linarith only [hp,ha]),hp]
  have hn : 995/1000*s^2 ≤ kernelN s (graph c 0 s) := by
    rw [Ceiling.radial,Ceiling.gap_eq]
    linarith only [pow_le_pow_left₀ (by positivity) h1 2,Wedge.cosh_low (graph c 0 s),
      pow_le_pow_left₀ (by positivity) hx 2,sq_nonneg s]
  have h := Real.log_le_log (by positivity) hn
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h
  norm_num at h
  linarith only [h,Tip.tangent (P := 1) (R := 995/1000) (by norm_num) (by norm_num),Real.log_one]

theorem first (hd : d ∈ Domain) (hs : Regular d s) (hu : s ≤ 2*d)
    (h : |t-y| ≤ a*|s-d|) (ha : a ∈ Icc 0 (1172/1000))
    (he : 501/1000*a^2+1/2 ≤ Real.exp b) :
    Real.log (kernelDminus d t s y) ≤ 2*Real.log (s-d)+b := by
  have hx : |s-d| ≤ d := abs_le.mpr ⟨by linarith [hs.1.1],by linarith⟩
  have ha' := mul_le_mul ha.2 hx (abs_nonneg _) (by norm_num)
  have hv := Tip.cosh_small ⟨abs_nonneg _,show |t-y| ≤ 1/50 by linarith [hd.2]⟩
  rw [Real.cosh_abs,sq_abs] at hv
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,sq_abs] at hh
  have hu' : kernelDminus d t s y ≤ Real.exp b*(s-d)^2 := by
    unfold kernelDminus
    linarith only [hv,hh,one_sub_cos_le_quad (s-d),mul_le_mul_of_nonneg_right he (sq_nonneg (s-d))]
  have hl := Real.log_le_log (Ceiling.pos hd hs).2.1 hu'
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ (sub_ne_zero.mpr hs.2.1)),
    Real.log_exp,Real.log_pow] at hl
  push_cast at hl
  linarith only [hl]

def Peak (c : List ℚ) (b : ℝ) := ∀ d ∈ Domain, ∀ s, Regular d s → s ≤ 2*d →
  Real.log (kernelDminus d (graph c 0 d) s (graph c 0 s)) ≤ 2*Real.log (s-d)+b

theorem peak3 : Peak c3 (18/100) := by
  intro d hd s hs hu
  apply first hd hs hu (Arc.lip Arc.shape3 hs.1 (Ceiling.phase hd)) ⟨by norm_num,le_rfl⟩
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 18/100) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith only [he]

theorem peak4 : Peak c4 (7/100) := by
  intro d hd s hs hu
  have hl := lip4 (s := s) (d := d) ⟨hs.1.1,by linarith [hd.2]⟩
    ⟨hd.1,by linarith [hd.2]⟩
  apply first hd hs hu hl ⟨by norm_num,by norm_num⟩
  linarith only [Real.add_one_le_exp (7/100)]

end
end VortexM2.LongArc
