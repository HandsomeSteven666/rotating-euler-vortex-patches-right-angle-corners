import VortexM2.SharpPieces

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def value (m : ℕ) (d t : ℝ) :=
  (3766/1000+2*Real.log (t/d))*d^2 - (94/100*t^2-d^2)*Real.log (endY/t)
    - (minMass m+94/300+13/100)*t^2 - 3198/1000*(t^2-d^2)
    + 27/10*d^3/(endY-t) - t/endY*d^2

theorem log_gain (hd : d ∈ Span) (ht : High d t) :
    Real.log ((endY-t)/d) ≤ Real.log (endY/t)+Real.log (t/d)-t/endY := by
  have hp := hd.1
  have h := bounds hd ht
  have h0 := h.1
  have he : 0 < endY := by norm_num [endY]
  have ha : 0 < endY-t := by linarith [h.2.2.1]
  have hl := Real.log_le_sub_one_of_pos (div_pos ha he)
  rw [Real.log_div ha.ne' he.ne',sub_div,div_self he.ne'] at hl
  rw [Real.log_div ha.ne' hp.ne',Real.log_div he.ne' h0.ne',Real.log_div h0.ne' hp.ne']
  linarith only [hl]

theorem roof_integral (m : ℕ) (hd : d ∈ Span) (ht : High d t) :
    Integrable (roof m d t) (heightMeasure (8/5)) ∧
    (∫ y, roof m d t y ∂heightMeasure (8/5)) ≤ value m d t := by
  obtain ⟨i,hi⟩ := head_integral m hd ht
  obtain ⟨j,hj⟩ := core_integral hd ht
  obtain ⟨k,hk⟩ := tail_integral hd ht
  have l : Integrable (fun y => clip t (headPart m d t) y + core d t y)
      (heightMeasure (8/5)) := i.add j
  refine ⟨l.add k,?_⟩
  unfold roof value
  rw [integral_add l k,integral_add i j]
  linarith only [hi,hj,hk,mul_le_mul_of_nonneg_right (log_gain hd ht) (sq_nonneg d)]

theorem upper (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Span)
    (ht : High d t) :
    4*Real.pi*H m G d t ≤ value m d t + 4*Real.pi*((t-height m t)*flux m G) := by
  obtain ⟨hi,he⟩ := Wedge.balance (phase hd) hg.2 ((Cell.walls m).cap hg) m t
  obtain ⟨hj,hj'⟩ := roof_integral m hd ht
  have hp := le_trans (integral_mono_ae hi hj (by
    have hn : ∀ᵐ y ∂heightMeasure (8/5), y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 (8/5)) measurableSet_Ioc] with y hy hy'
    exact roof_ok hm hg hd ht hy' hy)) hj'
  linarith only [he,hp]

end
end VortexM2.Sharp
