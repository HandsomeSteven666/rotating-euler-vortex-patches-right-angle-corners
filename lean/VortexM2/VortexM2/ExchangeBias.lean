import VortexM2.ExchangeContinuous

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

theorem Rate.bias (h : Rate P u v) (hm : 2 ≤ m) (hf : Ridge.Data F)
    (hc : Continuous F) (hd : ContinuousOn P (Icc 0 Real.pi))
    (he : penalty u v (cut m) (corner m) ≤ allowance) (hs : s ∈ Ioc 0 Real.pi) :
    |Margin.mixed m F P s-profile m F P s| ≤ allowance := by
  have hi : Integrable (kernel m F P (cut m) (corner m) s) phaseMeasure :=
    (kernel_cont m hc hd s).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hr := cut_mem m
  have hp := corner_mem m
  have hg := integral_gap (term_meas m hf.meas h.measurable s) hi
    (((cover_int s (cut m)).const_mul (u*cut m)).add'' ((Clip.extra_int m hf hp.1).const_mul v))
    ((regular_ae s).mono fun _ hh => h.pointwise hm hf hs hr.1 hp.1 hh)
  rw [integral_add ((cover_int s (cut m)).const_mul (u*cut m)) ((Clip.extra_int m hf hp.1).const_mul v),
    integral_const_mul,integral_const_mul,cover_mass hs hr] at hg
  have ha := mul_le_mul_of_nonneg_left (Clip.fee0_bounds m hf hp).2 h.bounds.1
  rw [Clip.fee0] at ha
  unfold penalty at he
  rw [Margin.mixed,profile,abs_le]
  constructor <;> linarith only [hg.1,hg.2,ha,he]

theorem bias_two (i : Dozen.Id) (hs : s ∈ Ioc (0:ℝ) Real.pi) :
    |Dozen.q i s-profile 2 Scalar.old (Dozen.ratio i) s| ≤ 1/320 :=
  (rate_two i).bias (by decide) Ridge.data2 (clampedCandidate_continuous oldCoefficients)
    (Dozen.ratio_cont i) allowances.1 hs

theorem bias_three (hs : s ∈ Ioc (0:ℝ) Real.pi) :
    |Solo.q s-profile 3 Solo.F Solo.ratio s| ≤ 1/320 :=
  rate_three.bias (by decide) Ridge.data3 Solo.profile_F.cont solo_cont allowances.2.1 hs

end
end VortexM2.Exchange
