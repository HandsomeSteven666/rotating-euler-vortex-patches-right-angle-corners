import VortexM2.ClipSoft

open Set MeasureTheory Filter
namespace VortexM2.Clip
noncomputable section
variable {d s y t x z a b r u v : ℝ} {F C : ℝ → ℝ} {m i j : ℕ}

def diff (A C : ℝ → ℝ) (k s : ℝ) := |A s - k*C s|
def score (A C : ℝ → ℝ) (k : ℝ) := ∫ s, diff A C k s ∂phaseMeasure

variable {A : ℝ → ℝ}

theorem diff_int (ha : Integrable A phaseMeasure) (hc : Integrable C phaseMeasure) (k : ℝ) :
    Integrable (diff A C k) phaseMeasure := (ha.sub (hc.const_mul k)).abs

theorem segment (ha : Integrable A phaseMeasure) (hc : Integrable C phaseMeasure)
    (hx : x ∈ Icc a b) (hl : score A C a ≤ z) (hu : score A C b ≤ z) : score A C x ≤ z := by
  have h1 := sub_nonneg.mpr hx.1
  have h2 := sub_nonneg.mpr hx.2
  rcases hx.1.eq_or_lt with h|h
  · rwa [← h]
  have hp := sub_pos.mpr (h.trans_le hx.2)
  have he (s : ℝ) : (b-a)*diff A C x s ≤
      (b-x)*diff A C a s + (x-a)*diff A C b s := by
    unfold diff
    rw [← abs_of_pos hp,← abs_mul,
      show (b-a)*(A s-x*C s) = (b-x)*(A s-a*C s)+(x-a)*(A s-b*C s) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg h2,abs_of_nonneg h1]
  have hi := integral_mono ((diff_int ha hc x).const_mul (b-a))
    (((diff_int ha hc a).const_mul (b-x)).add ((diff_int ha hc b).const_mul (x-a))) he
  simp only [Pi.add_apply] at hi
  rw [integral_add ((diff_int ha hc a).const_mul _) ((diff_int ha hc b).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at hi
  apply le_of_mul_le_mul_left _ hp
  exact hi.trans ((add_le_add (mul_le_mul_of_nonneg_left hl h2)
    (mul_le_mul_of_nonneg_left hu h1)).trans_eq (by ring))

end
end VortexM2.Clip
