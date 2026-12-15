import VortexM2.SharpLower
import VortexM2.SharpShort

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem signs5 (hd : d ∈ Portion 5) : Cell.Signs 5 d := by
  intro G hg
  have ha := hd.2
  norm_num [divisor] at ha
  have he : d ∈ Short := ⟨(span (zone hd)).1,by linarith⟩
  have ht := (bound5 hd).2
  have hp := he.1
  refine ⟨below5 hg hd,?_⟩
  have hb : High d (Cell.top 5 d) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h := upper_short (k := 1676/1000) (by decide) (by decide) hg he hb (by norm_num)
  norm_num [minMass] at h
  apply neg_of_mul_neg_right _ (show 0 ≤ 4*Real.pi by positivity)
  linarith only [h,pow_le_pow_left₀ (by positivity) ht.1 2,sq_pos_of_pos hp]

theorem signs6 (hd : d ∈ Portion 6) : Cell.Signs 6 d := by
  intro G hg
  have ha := hd.2
  norm_num [divisor] at ha
  have he : d ∈ Short := ⟨(span (zone hd)).1,by linarith⟩
  have ht := (bound6 hd).2
  have hp := he.1
  refine ⟨below67 (by decide) (by decide) hg he (bound6 hd).1,?_⟩
  have hb : High d (Cell.top 6 d) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h := upper_short (k := 1397/1000) (by decide) (by decide) hg he hb (by norm_num)
  norm_num [minMass] at h
  apply neg_of_mul_neg_right _ (show 0 ≤ 4*Real.pi by positivity)
  linarith only [h,pow_le_pow_left₀ (by positivity) ht.1 2,sq_pos_of_pos hp]

theorem signs7 (hd : d ∈ Portion 7) : Cell.Signs 7 d := by
  intro G hg
  have ha := hd.2
  norm_num [divisor] at ha
  have he : d ∈ Short := ⟨(span (zone hd)).1,by linarith⟩
  have ht := (bound7 hd).2
  have hp := he.1
  refine ⟨below67 (by decide) (by decide) hg he (bound7 hd).1,?_⟩
  have hb : High d (Cell.top 7 d) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h := upper_short (k := 1197/1000) (by decide) (by decide) hg he hb (by norm_num)
  norm_num [minMass] at h
  apply neg_of_mul_neg_right _ (show 0 ≤ 4*Real.pi by positivity)
  linarith only [h,pow_le_pow_left₀ (by positivity) ht.1 2,sq_pos_of_pos hp]

theorem signs8 (hd : d ∈ Portion 8) : Cell.Signs 8 d := by
  intro G hg
  have ht := (bound8 hd).2
  refine ⟨below8 hg hd,?_⟩
  apply neg_of_mul_neg_right _ (show 0 ≤ 4*Real.pi by positivity)
  have h := upper8 hg (span (zone hd)) (t := Cell.top 8 d)
    (by linarith [ht.1]) (by linarith [ht.2])
  linarith only [h,sq_nonneg d]

theorem signs (hm : 5 ≤ m) (hu : m ≤ 8) (hd : d ∈ Ioc 0 (1/(divisor m:ℝ))) :
    Cell.Signs m d := by
  rcases le_or_gt d (1/10000) with h|h
  · exact ContactArc.signs hm hu ⟨hd.1,h⟩
  have he : d ∈ Portion m := ⟨h,hd.2⟩
  interval_cases m
  · exact signs5 he
  · exact signs6 he
  · exact signs7 he
  exact signs8 he

#print axioms signs
#print axioms signs8

end
end VortexM2.Sharp
