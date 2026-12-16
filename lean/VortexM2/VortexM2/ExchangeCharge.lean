import VortexM2.ExchangeBracket
import VortexM2.PivotCheck

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open Pivot
variable {I : Bracket}

def Load (m : ℕ) (F : ℝ → ℝ) (I : Bracket) (d r p x s l h : ℝ) : Prop :=
  l ≤ 0 ∧ |rowTerm m F d r p s-x*I.lo s| ≤ h ∧ |rowTerm m F d r p s-x*I.hi s| ≤ h

theorem chord (hc : y ∈ Icc a b) (hl : |u-x*a| ≤ z) (hr : |u-x*b| ≤ z) :
    |u-x*y| ≤ z := by
  rw [abs_le] at hl hr ⊢
  rcases le_total 0 x with h|h
  · constructor <;> linarith only [hl.2,hr.1,mul_le_mul_of_nonneg_left hc.1 h,
      mul_le_mul_of_nonneg_left hc.2 h]
  constructor <;> linarith only [hl.1,hr.2,mul_le_mul_of_nonpos_left hc.1 h,
    mul_le_mul_of_nonpos_left hc.2 h]

theorem charge (h : Table (Load m F I d r p x) 0 Real.pi u v) (hc : I.Holds C)
    (hi : Integrable (rowTerm m F d r p) phaseMeasure) (hj : Integrable C phaseMeasure) :
    Clip.score (rowTerm m F d r p) C x ≤ v := by
  apply (h.integral (Clip.diff_int hi hj x).aestronglyMeasurable _).2.2
  filter_upwards [regular_ae d] with s hs
  intro l k hl
  exact ⟨hl.1.trans (abs_nonneg _),chord (hc s hs.1) hl.2.1 hl.2.2⟩

theorem row_integrable (hm : m = 2 ∨ m = 3) (hf : Ridge.Data F) (hd : d ∈ Ioc 0 Real.pi)
    (hr : r ∈ Ioc 0 d) (hp : 0 < p) (hi : Clip.SourceInt m F d) :
    Integrable (massTerm m F d r p) phaseMeasure ∧
    Integrable (rowTerm m F d r p) phaseMeasure := by
  have hl : Integrable (Clip.layer m F d r p) phaseMeasure := by
    refine ((Clip.row_int m hf hd hr).add (Clip.extra_int m hf hp)).congr ?_
    exact Eventually.of_forall fun t => (Clip.layer_eq m F d r p t).symm
  have hu := Clip.reduced_int hf hd hr hp hi
  constructor
  · refine (hl.const_mul d⁻¹).congr ?_
    filter_upwards [regular_ae d] with t ht
    rw [(rows hm F hd hr hp ht).1,inv_mul_cancel_left₀ hd.1.ne']
  refine (hu.const_mul (d^2)⁻¹).congr ?_
  filter_upwards [regular_ae d] with t ht
  rw [(rows hm F hd hr hp ht).2,inv_mul_cancel_left₀ (pow_ne_zero _ hd.1.ne')]

end
end VortexM2.Exchange
