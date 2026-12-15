import VortexM2.ClipWeighted

open Set MeasureTheory Filter
namespace VortexM2.Clip
noncomputable section
variable {d s y t x z a b r u v : ℝ} {F C : ℝ → ℝ} {m i j : ℕ}

def soft (d r t s y : ℝ) :=
  2*t + 2*Real.log (kernelN s y) - Real.log (max (kernelDminus d t s y) (limit r))
    - Real.log (max (kernelDplus d t s y) (limit r))

def row (m : ℕ) (F : ℝ → ℝ) (d r s : ℝ) := Sector.weight m (F s) * soft d r (F d) s (F s)

def mass (m : ℕ) (F : ℝ → ℝ) (d r : ℝ) := ∫ s, row m F d r s ∂phaseMeasure

def raw (m : ℕ) (F : ℝ → ℝ) (d r s : ℝ) := s * (row m F d r s -
  2 * Sector.height m (F d) * (Sector.weight m (F s) * kernelU s (F s)))

def exactRow (m : ℕ) (F : ℝ → ℝ) (C : ℝ → ℝ) (d s : ℝ) :=
  s * Low.density m F d s - (d * Scalar.total m F d) * C s

theorem row_eq (m : ℕ) (F : ℝ → ℝ) (d r s : ℝ) :
    row m F d r s = Ridge.integrand m F d s - loss m F d r s := by
  unfold row soft Ridge.integrand kernelW loss excess drop
  ring

theorem raw_eq (m : ℕ) (F : ℝ → ℝ) (d r s : ℝ) :
    raw m F d r s = s * Low.density m F d s - s * loss m F d r s := by
  rw [raw,row_eq]
  unfold Low.density Sector.K Ridge.integrand
  ring

theorem row_int (m : ℕ) (h : Ridge.Data F) (hd : d ∈ Ioc 0 Real.pi) (hr : r ∈ Ioc 0 d) :
    Integrable (row m F d r) phaseMeasure :=
  ((h.int m (Ioc_subset_Icc_self hd)).sub (loss_int m h hd hr)).congr
    (Eventually.of_forall fun s => (row_eq m F d r s).symm)

theorem total_eq (m : ℕ) (h : Ridge.Data F) (hd : d ∈ Ioc 0 Real.pi) (hr : r ∈ Ioc 0 d) :
    Scalar.total m F d = mass m F d r + cost m F d r := by
  rw [mass,cost,← integral_add (row_int m h hd hr) (loss_int m h hd hr)]
  change (∫ s, Ridge.integrand m F d s ∂phaseMeasure) = _
  apply integral_congr_ae
  filter_upwards with s
  rw [row_eq,sub_add_cancel]

end
end VortexM2.Clip
