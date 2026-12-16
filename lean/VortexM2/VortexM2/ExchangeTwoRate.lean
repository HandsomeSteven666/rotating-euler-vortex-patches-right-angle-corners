import VortexM2.ExchangeChart

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open QPoly

theorem scaled_lip (i : Dozen.Id) (hs : s ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 Real.pi) :
    |s*Dozen.ratio i s-t*Dozen.ratio i t| ≤ 12800*|s-t| := by
  have h1 (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) :=
    (real_derivative (scaledPoly i) x).hasDerivWithinAt (s:=Icc (0:ℝ) 1)
  have h2 (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      ‖eval (differentiate (scaledPoly i)) x‖ ≤ 3000 := by
    rw [Real.norm_eq_abs]
    exact (controls i hx).2.2
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le h1 h2
    (chart_range ht) (chart_range hs)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,(eval_prices i hs).2,(eval_prices i ht).2] at he
  linarith only [he,chart_lip hs ht]

theorem ratio_cap (i : Dozen.Id) (hs : s ∈ Ioc 0 Real.pi) :
    |Dozen.ratio i s| ≤ 12615 ∧ |s*Dozen.ratio i s| ≤ 165 := by
  obtain ⟨h1,h2,_⟩ := controls i (chart_range hs)
  rw [(eval_prices i hs).1] at h1
  rw [(eval_prices i hs).2] at h2
  exact ⟨h1,h2⟩

theorem ratio_motion (i : Dozen.Id) (hs : s ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 Real.pi) :
    |s*(Dozen.ratio i s-Dozen.ratio i t)| ≤ 25415*|t-s| := by
  rw [show s*(Dozen.ratio i s-Dozen.ratio i t) =
    s*Dozen.ratio i s-t*Dozen.ratio i t+(t-s)*Dozen.ratio i t by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (t-s)]
  have hh := mul_le_mul_of_nonneg_left (ratio_cap i ht).1 (abs_nonneg (t-s))
  have he := scaled_lip i hs ht
  rw [abs_sub_comm s t] at he
  linarith only [he,hh]

end
end VortexM2.Exchange
