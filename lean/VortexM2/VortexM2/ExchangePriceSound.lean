import VortexM2.ExchangePriceRows

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open QPoly

theorem real_derivative (q : QPoly.P) (s : ℝ) :
    HasDerivAt (eval q) (eval (differentiate q) s) s := by
  induction q with
  | nil => exact hasDerivAt_const s 0
  | cons c q ih =>
    have h := (hasDerivAt_const s (c:ℝ)).add ((hasDerivAt_id' s).mul ih)
    exact h.congr_deriv (by simp [differentiate,eval_add,eval])

theorem price_sound {q : QPoly.P} {c : ℚ}
    (h : checkPoly q c = true) (hx : x ∈ Icc (0:ℝ) 1) :
    |eval q x| ≤ (c:ℝ) :=
  leafChecks_sound q _ c h hx.1 hx.2

theorem half_sound {q : QPoly.P} {c : ℚ}
    (h : halfChecks q c = true) (hx : x ∈ Icc (0:ℝ) 1) :
    |eval q x| ≤ (c:ℝ) := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  rcases le_total x (1/2) with ht|ht
  · have he := price_sound h1 (show 2*x ∈ Icc (0:ℝ) 1 from
      ⟨by linarith only [hx.1],by linarith only [ht]⟩)
    rw [eval_linearComp] at he
    convert he using 3
    norm_num;ring
  have he := price_sound h2 (show 2*x-1 ∈ Icc (0:ℝ) 1 from
    ⟨by linarith only [ht],by linarith only [hx.2]⟩)
  rw [eval_linearComp] at he
  convert he using 3
  norm_num;ring

theorem controls (i : Dozen.Id) (hx : x ∈ Icc (0:ℝ) 1) :
    |eval (ratioPoly i) x| ≤ 12615 ∧ |eval (scaledPoly i) x| ≤ 165 ∧
      |eval (differentiate (scaledPoly i)) x| ≤ 3000 := by
  have h := price_checked i
  simp only [priceCheck,Bool.and_eq_true] at h
  exact ⟨by simpa using price_sound h.1.1 hx,by simpa using half_sound h.1.2 hx,
    by simpa using half_sound h.2 hx⟩

end
end VortexM2.Exchange
