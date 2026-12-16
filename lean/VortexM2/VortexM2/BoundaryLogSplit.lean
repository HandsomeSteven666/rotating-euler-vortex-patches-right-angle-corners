import VortexM2.BoundaryLogStitch

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

def shortDensity (m : ℕ) (F : ℝ → ℝ) (d s : ℝ) :=
  (m:ℝ)/d^2 * ∑ k ∈ Finset.range m, nearPair (mfoldPolarPoint m d (F d))
    (polarUnit (Orbit.angle m k s)) (rad m (F s))

def short (m : ℕ) (F : ℝ → ℝ) (d : ℝ) :=
  ∫ s in Iic (96*d), shortDensity m F d s ∂phaseMeasure

def long (m n : ℕ) (F : ℝ → ℝ) (d : ℝ) :=
  (m:ℝ)/d^2 * combine (width m (96*d)) (mfoldPolarPoint m d (F d)) (moment m F (96*d)) n

theorem long_eq (hm : 1 ≤ m) (hf : Measurable F) (hd : 0 < d) (n : ℕ) :
    (∫ s in Ioi (96*d), pureDensity m n F d s ∂phaseMeasure) = long m n F d := by
  have he : pureDensity m n F d =ᵐ[phaseMeasure.restrict (Ioi (96*d))]
      fun s => (m:ℝ)/d^2 * combine (width m (96*d)) (mfoldPolarPoint m d (F d))
        (modes m F (96*d) s) n := by
    filter_upwards [ae_restrict_of_ae (regular_ae 0),
      ae_restrict_mem (μ:=phaseMeasure) measurableSet_Ioi] with s hs hh
    exact density_far hm hd hs.1 hh F n
  have hi := modes_int hm hf (by positivity : 0 < 96*d)
  rw [integral_congr_ae he,integral_const_mul,combine_integral
    (f:=modes m F (96*d)) (μ:=phaseMeasure.restrict (Ioi (96*d))) hi]
  rfl

theorem short_eq (m n : ℕ) (F : ℝ → ℝ) (d : ℝ) :
    (∫ s in Iic (96*d), pureDensity m n F d s ∂phaseMeasure) = short m F d := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=phaseMeasure) measurableSet_Iic] with s hs
  change s ≤ 96*d at hs
  simp only [pureDensity,if_neg (not_lt.mpr hs),shortDensity]

theorem separated (hm : 2 ≤ m) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi)
    (n : ℕ) (α : ℤ) :
    adjusted m n F α d =
      short m F d + long m n F d + gain m d (F d)*target m α := by
  have hi := (split_area hm hf hd n).1
  rw [adjusted,← integral_add_compl (measurableSet_Iic (a:=96*d)) hi,compl_Iic,
    short_eq,long_eq (by omega : 1 ≤ m) hf.meas hd.1]

end
end VortexM2.BoundaryLog
