import VortexM2.SoloRows

open Set MeasureTheory
namespace VortexM2.Solo
open Rank Scalar Low
noncomputable section
variable {d s : ℝ}

/-- Rational model for the single common source moment. -/
def proxy (s : ℝ) :=
  (1438/1000 - (552/1000)*s + (1053/10000)*s^2) -
    (5/4)/(s + 1/4) + (204/1000)/(s + 1/4)^2

def flat (d s : ℝ) :=
  s * Low.density 3 F d s - (d * B d) * u d * proxy s

def Gap : Prop := (∫ s, |q s - proxy s| ∂phaseMeasure) ≤ 1/20
def Flat : Prop := ∀ d ∈ Ioc 0 Real.pi,
  (∫ s, |flat d s| ∂phaseMeasure) ≤ |d * B d| * (4/5)

theorem proxy_int : Integrable proxy phaseMeasure := by
  have h : ContinuousOn proxy (Icc 0 Real.pi) := by
    have hp : ∀ s ∈ Icc (0:ℝ) Real.pi, s + 1/4 ≠ 0 :=
      fun _ hs => (add_pos_of_nonneg_of_pos hs.1 (by norm_num)).ne'
    have hc : ContinuousOn (fun s : ℝ => s+1/4) (Icc 0 Real.pi) :=
      continuousOn_id.add continuousOn_const
    exact ((show ContinuousOn (fun s : ℝ => 1438/1000 - (552/1000)*s +
      (1053/10000)*s^2) (Icc 0 Real.pi) by fun_prop).sub (continuousOn_const.div hc hp)).add
        (continuousOn_const.div (hc.pow 2) (fun t ht => pow_ne_zero 2 (hp t ht)))
  exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem q_int (e : Low.e3) : Integrable q phaseMeasure :=
  (v_int.add (product_int e).integral_prod_right).congr (coeff_eq e)

theorem raw_int (hd : d ∈ Ioc 0 Real.pi) :
    Integrable (fun s => s * Low.density 3 F d s) phaseMeasure :=
  Sector.source_int (m := 3) (by decide) ⟨hd.1.le,hd.2⟩ (cap_F d hd).1
    profile_F.cont.measurable cap_F (show Measurable (fun s : ℝ => s) from measurable_id)
    zero_le_one (fun _ hs => by rw [abs_of_pos hs.1,one_mul])

end
end VortexM2.Solo
