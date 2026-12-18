import VortexM2.SapDerivative

open Set MeasureTheory Filter
namespace VortexM2.Sap
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog
variable {D Q : ℝ → ℝ}

theorem inverse_integral (ha : 0 < a) (hb : a ≤ b) :
    IntervalIntegrable (fun s : ℝ => s⁻¹) volume a b ∧
    (∫ s in a..b, s⁻¹) = time a-time b := by
  have hi : ContinuousOn (fun s : ℝ => s⁻¹) (Icc a b) :=
    continuousOn_id.inv₀ (fun _ hs => (ha.trans_le hs.1).ne')
  have hh := hi.intervalIntegrable_of_Icc (μ:=volume) hb
  refine ⟨hh,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
    (Real.continuousOn_log.mono (fun _ hs => (ha.trans_le hs.1).ne'))
    (fun _ hs => Real.hasDerivAt_log (ha.trans hs.1).ne') hh,time,time]
  ring

theorem rate_integrable (h : ℝ) (n : ℕ) (ha : 0 < a) (hb : a ≤ b)
    (hp : Continuous P) (hd : Continuous D) :
    IntervalIntegrable (rate h n P D) volume a b := by
  have hv : ∀ s ∈ Icc a b, s ≠ 0 := fun _ hs => (ha.trans_le hs.1).ne'
  have ht : ContinuousOn time (Icc a b) :=
    continuousOn_const.sub (Real.continuousOn_log.mono (fun _ hs => hv _ hs))
  have hr : ContinuousOn (fun s => h/s) (Icc a b) := continuousOn_const.div continuousOn_id hv
  exact (((hr.pow (n+1)).mul ((hd.comp_continuousOn ht).add (continuousOn_const.mul
    (hp.comp_continuousOn ht)))).neg).intervalIntegrable_of_Icc hb

theorem local_error (hm : 1 ≤ m) (hf : Measurable F) (hh : 0 < h)
    (ha : h ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (hp : Continuous P) (hd : Continuous D) (hv : ∀ t, HasDerivAt P (D t) t)
    (he : ∀ s ∈ Icc a b, |modes m F s s (n+1)-(D (time s)+n*P (time s))| ≤ e) :
    |(∫ s in a..b, modes m F h s (n+1)) + weighted h n P b - weighted h n P a| ≤
      e*h*(time a-time b) := by
  have hl := hh.trans_le ha
  have hi := mode_interval hm hf hh ha hab hb (n+1)
  have hr := rate_integrable h n hl hab hp hd
  have hw := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=weighted h n P)
    (fun s hs => weighted_deriv h n (hl.trans_le ((uIcc_of_le hab ▸ hs : s ∈ Icc a b).1)) (hv _)) hr
  have hu := inverse_integral hl hab
  rw [add_sub_assoc,← hw,← intervalIntegral.integral_add hi hr,← hu.2,
    ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
    (intervalIntegral.integral_mono_on hab (hi.add hr).abs (hu.1.const_mul _) ?_)
  intro s hs
  exact rate_error hh (ha.trans hs.1) (he _ hs)

end
end VortexM2.Sap
