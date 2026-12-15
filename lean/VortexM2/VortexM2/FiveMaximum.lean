import VortexM2.FiveColumns

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def limit (d s : ℝ) := max (vertical d level s) (vertical d roof s)

theorem max_int (hd : d ∈ Icc 0 Real.pi) :
    Integrable (limit d) phaseMeasure :=
  (vert_int hd inside.1.le).sup (vert_int hd (inside.1.trans inside.2).le)

theorem post_col (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (hr : Regular Real.pi s)
    (hz : z ∈ Icc level roof) : vertical d z s ≤ limit d s := by
  rcases hz.2.eq_or_lt with h|h
  · rw [h]
    exact le_max_right _ _
  have hm := raw_increasing hd hs
  have hi := diff_int hd hs hr
  have h0 : IntervalIntegrable (fun _ => (0:ℝ)) volume level z :=
    continuous_const.intervalIntegrable _ _
  rcases le_total (raw d s z) 0 with hp|hp
  · apply le_trans _ (le_max_left _ _)
    have hh := intervalIntegral.integral_mono_on_of_le_Ioo hz.1 (hi _ _) h0 (by
      intro y hy
      rw [raw_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg two_pos.le (Vertical.wpos _ _).le)
        ((hm ⟨hy.1.le,hy.2.trans h⟩ ⟨hz.1,h⟩ hy.2.le).trans hp))
    rw [intervalIntegral.integral_zero] at hh
    rw [vertical,vertical,← intervalIntegral.integral_add_adjacent_intervals (hi 0 level) (hi _ _)]
    exact add_le_of_nonpos_right hh
  apply le_trans _ (le_max_right _ _)
  have hh : (∫ _ in z..roof, (0:ℝ)) ≤ ∫ y in z..roof, diff d s y := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hz.2
      (continuous_const.intervalIntegrable _ _) (hi _ _)
    intro y hy
    rw [raw_eq]
    exact mul_nonneg (mul_nonneg two_pos.le (Vertical.wpos _ _).le)
      (hp.trans (hm ⟨hz.1,h⟩ ⟨hz.1.trans hy.1.le,hy.2⟩ hy.1.le))
  rw [intervalIntegral.integral_zero] at hh
  rw [vertical,vertical,← intervalIntegral.integral_add_adjacent_intervals (hi 0 z) (hi z roof)]
  exact le_add_of_nonneg_right hh

end
end VortexM2.Five
