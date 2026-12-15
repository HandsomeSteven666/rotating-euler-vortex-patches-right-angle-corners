import VortexM2.ContactArcStrength

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

def bodyCost (t y : ℝ) := 94/100*t^2*y⁻¹ + 156/1000*t^3*(y^2)⁻¹

theorem body_cost (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (ht : 0 < t)
    (hy : y ∈ Ioc t endY) : bodyCost t y ≤ weight m y*loss (cutHeight G y) t y := by
  have hp := ht.trans hy.1
  have he : y ∈ Ioc 0 endY := ⟨hp,hy.2⟩
  have hh := mul_le_mul_of_nonneg_left (strong_debit hg he ht hy.1) (wpos m y).le
  have hf := mul_le_mul_of_nonneg_left (price hm hg he)
    (by positivity : 0 ≤ 3*y^2*t^2+y*t^3/2)
  have hl : 3*y^2*bodyCost t y ≤ (3*y^2*t^2+y*t^3/2)*(94/100*y⁻¹) := by
    unfold bodyCost
    rw [show 3*y^2*(94/100*t^2*y⁻¹+156/1000*t^3*(y^2)⁻¹) =
        3*(94/100*t^2*y+156/1000*t^3) by field_simp; ring,
      ← mul_assoc,← div_eq_mul_inv,le_div_iff₀ hp]
    linarith only [mul_nonneg (pow_nonneg ht.le 3) hp.le]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*y^2)
  linarith only [hl,hf,hh]

end
end VortexM2.ContactArc
