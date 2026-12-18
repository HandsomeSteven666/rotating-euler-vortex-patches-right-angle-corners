import VortexM2.CloverPrimitive

open Filter Set
namespace VortexM2.Clover
noncomputable section
open Sector
open BoundaryLog
open Primitive (rad)
open Graded (place table)
open Complex (log)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open MeasureTheory
variable {ε δ : ℝ}

/-- A segment is certified by differentiation, then values may be joined or rounded. -/
inductive Track (f : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ → Prop
  | step {a b ε : ℝ} (g : ℝ → ℝ) (hab : a ≤ b)
      (h : ∀ x ∈ Icc a b, ∃ v, HasDerivAt g v x ∧ |f x-v| ≤ ε) :
      Track f a b (g b-g a) (ε*(b-a))
  | join {a b c v w ε δ : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
      (hl : Track f a b v ε) (hr : Track f b c w δ) : Track f a c (v+w) (ε+δ)
  | round {a b v w ε δ : ℝ} (h : Track f a b v ε) (hd : ε+|v-w| ≤ δ) :
      Track f a b w δ

theorem derivative_bound (hi : IntervalIntegrable F volume a b) (hab : a ≤ b)
    (hg : ∀ x ∈ Icc a b, ∃ v, HasDerivAt G v x ∧ |F x-v| ≤ ε) :
    |(∫ x in a..b, F x)-(G b-G a)| ≤ ε*(b-a) := by
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt G (deriv G x) x ∧ |F x-deriv G x| ≤ ε := by
    obtain ⟨v,hv,he⟩ := hg x hx
    rw [hv.deriv]
    exact ⟨hv,he⟩
  have hu : IntervalIntegrable (deriv G) volume a b := by
    rw [intervalIntegrable_iff',uIcc_of_le hab]
    have ht := hi.abs.add ((show Continuous (fun _ : ℝ => ε) from continuous_const).intervalIntegrable a b)
    rw [intervalIntegrable_iff',uIcc_of_le hab] at ht
    refine ht.mono' (measurable_deriv G).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs]
    have he := abs_sub_le (deriv G x) (F x) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at he
    change |deriv G x| ≤ |F x|+ε
    linarith only [he,(hd x hx).2]
  have h₁ : ∀ x ∈ uIcc a b, HasDerivAt G (deriv G x) x := by
    rw [uIcc_of_le hab]
    exact fun x hx => (hd x hx).1
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt h₁ hu,
    ← intervalIntegral.integral_sub hi hu,← Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le hab] at hx
  rw [Real.norm_eq_abs]
  exact (hd _ (Ioc_subset_Icc_self hx)).2

theorem Track.sound (h : Track F a b s ε) (hi : IntervalIntegrable F volume a b) :
    |(∫ x in a..b, F x)-s| ≤ ε := by
  induction h with
  | step g hab hg => exact derivative_bound hi hab hg
  | @join a b c v w ε δ hab hbc _ _ ih₁ ih₂ =>
    have hl : IntervalIntegrable F volume a b := hi.mono_set (by
      rw [uIcc_of_le hab,uIcc_of_le (hab.trans hbc)]; exact Icc_subset_Icc le_rfl hbc)
    have hr : IntervalIntegrable F volume b c := hi.mono_set (by
      rw [uIcc_of_le hbc,uIcc_of_le (hab.trans hbc)]; exact Icc_subset_Icc hab le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (ih₁ hl) (ih₂ hr))
  | @round a b v w ε δ _ hd ih =>
    exact (abs_sub_le _ v _).trans ((add_le_add (ih hi) le_rfl).trans hd)

end
end VortexM2.Clover
