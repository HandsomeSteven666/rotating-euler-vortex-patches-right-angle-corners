import VortexM2.RankMix

open Set MeasureTheory
namespace VortexM2.Rank
open FiniteCert
noncomputable section
variable {T V : Op} {S Z : ℝ}
open Scalar
variable {r : ℕ} {R : Rows} {K : ℝ → ℝ}

variable {m : ℕ} {F : ℝ → ℝ}

theorem joint_W (hf : Measurable F) :
    Measurable (fun p : ℝ × ℝ => kernelW p.1 (F p.1) p.2 (F p.2)) := by
  have hs : Measurable (fun p : ℝ × ℝ => F p.2) := hf.comp measurable_snd
  have ht : Measurable (fun p : ℝ × ℝ => F p.1) := hf.comp measurable_fst
  have hn := Real.measurable_log.comp ((Real.continuous_cosh.measurable.comp hs).sub
    (Real.continuous_cos.measurable.comp measurable_snd))
  have hu := Real.continuous_cosh.measurable.comp (ht.sub hs)
  have hl := Real.measurable_log.comp (hu.sub (Real.continuous_cos.measurable.comp
    (measurable_snd.sub measurable_fst)))
  have hr := Real.measurable_log.comp (hu.sub (Real.continuous_cos.measurable.comp
    (measurable_snd.add measurable_fst)))
  exact (((measurable_const.mul ht).add (measurable_const.mul hn)).sub hl).sub hr

theorem joint_physical (m : ℕ) (hf : Measurable F) : Joint (physical m F) := by
  have hw := joint_W hf
  have hwf : Measurable (fun p : ℝ × ℝ => Sector.weight m (F p.2)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (hf.comp measurable_snd))
  have htot : Measurable (total m F) :=
    ((hwf.mul hw).stronglyMeasurable.integral_prod_right' (ν := phaseMeasure)).measurable
  have hh : Measurable (fun p : ℝ × ℝ => Sector.height m (F p.1)) :=
    (measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hf.comp measurable_fst)))).div_const _
  have hu : Measurable (fun p : ℝ × ℝ => kernelU p.2 (F p.2)) :=
    measurable_const.add ((Real.continuous_sinh.measurable.comp (hf.comp measurable_snd)).div
      ((Real.continuous_cosh.measurable.comp (hf.comp measurable_snd)).sub
        (Real.continuous_cos.measurable.comp measurable_snd)))
  have hd : Measurable (fun p : ℝ × ℝ => Low.density m F p.1 p.2) :=
    hwf.mul (hw.sub ((measurable_const.mul hh).mul hu))
  have hc : Measurable (fun p : ℝ × ℝ => (clampPhase p.1 : ℝ)) :=
    (continuous_subtype_val.comp clampPhase_continuous).measurable.comp measurable_fst
  exact (hc.mul (htot.comp hc)).inv.neg.mul (measurable_snd.mul (hd.comp (hc.prodMk measurable_snd)))

end
end VortexM2.Rank
