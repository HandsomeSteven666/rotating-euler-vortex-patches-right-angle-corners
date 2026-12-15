import VortexM2.ContactArcCrest

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem saving_int (d : ℝ) :
    IntervalIntegrable (saving d) volume 0 (d/4) ∧
    (∫ v in (0:ℝ)..d/4, saving d v) = 17/64*d^2 := by
  have i : IntervalIntegrable (fun _ => Real.log (d/4)) volume 0 (d/4) :=
    continuous_const.intervalIntegrable _ _
  have j := (i.sub intervalIntegral.intervalIntegrable_log').const_mul (2*d)
  have k : IntervalIntegrable (fun _ => d/4) volume 0 (d/4) :=
    continuous_const.intervalIntegrable _ _
  have l : IntervalIntegrable (fun x : ℝ => x) volume 0 (d/4) :=
    continuous_id'.intervalIntegrable _ _
  have p := (k.sub l).const_mul (15/2:ℝ)
  refine ⟨j.sub p,?_⟩
  unfold saving
  rw [intervalIntegral.integral_sub j p,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub i intervalIntegral.intervalIntegrable_log',
    integral_log,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub k l,
    integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul]
  ring

theorem crest_int (hd : 0 < d) (ht : d ≤ t) :
    IntervalIntegrable (crest d) volume 0 t ∧
    (∫ v in (0:ℝ)..t, crest d v) ≤ (2-17/64)*d^2 - d*t/5 + 3/5*t^2 := by
  have hp := hd.trans_le ht
  obtain ⟨hi,he⟩ := major_int hd hp
  obtain ⟨hj,hf⟩ := saving_int d
  have hr := inter_eq_left.mpr (Ioc_subset_Ioc (le_refl (0:ℝ)) (show d/4 ≤ t by linarith))
  have hk : IntervalIntegrable ((Ioc 0 (d/4)).indicator (saving d)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le,IntegrableOn,
      integrable_indicator_iff measurableSet_Ioc,IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc,hr]
    exact hj.1
  have ha : (∫ v in (0:ℝ)..t, (Ioc 0 (d/4)).indicator (saving d) v) = 17/64*d^2 := by
    rw [intervalIntegral.integral_of_le hp.le,integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,hr,
      ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ d/4),hf]
  refine ⟨hi.sub hk,?_⟩
  unfold crest
  rw [intervalIntegral.integral_sub hi hk,ha]
  linarith only [he]

end
end VortexM2.ContactArc
