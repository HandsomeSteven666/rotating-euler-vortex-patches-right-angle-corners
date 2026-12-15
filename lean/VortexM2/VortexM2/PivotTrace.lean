import VortexM2.PivotNear
import VortexM2.Center34Trace

open Set MeasureTheory Filter
namespace VortexM2.Pivot
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

def free (d t s y : ℝ) :=
  2*t - Real.log (cell d (s-d) (t-y) * cell d (s+d) (t-y) / (cell d s y)^2)

theorem free_eq (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s) (t y : ℝ) :
    free d t s y = kernelW d t s y := by
  obtain ⟨hn,hm,hp⟩ := side hd hs t y
  have h := hd.1
  have he (a b : ℝ) : a/d^2*(b/d^2)/(kernelN s y/d^2)^2 = a*b/(kernelN s y)^2 := by
    field_simp
    ring
  rw [free,cell_eq h,cell_eq h,cell_eq h,he]
  change 2*t - Real.log (kernelDminus d t s y * kernelDplus d t s y / _) = _
  rw [Real.log_div (mul_pos hm hp).ne' (by positivity),Real.log_mul hm.ne' hp.ne',
    Real.log_pow,Nat.cast_ofNat,kernelW]
  ring

def integrand (m : ℕ) (d t s y : ℝ) :=
  weight m y * (if 2*d ≤ s then scaled m d t s y / s
    else (s/d * free d t s y - 2*(height m t/d)*fluxPart s y) / d)

def vertical (m : ℕ) (d t s b : ℝ) :=
  ∫ u in (0:ℝ)..b/s, integrand m d t s (s*u)

def total (m : ℕ) (F : ℝ → ℝ) (d : ℝ) :=
  ∫ s, vertical m d (F d) s (F s) ∂phaseMeasure

theorem integrand_eq (hm : m = 2 ∨ m = 3) (hd : d ∈ Ioc 0 Real.pi)
    (hs : Regular d s) (t y : ℝ) :
    s * (weight m y * K m d t s y) = d^2 * integrand m d t s y := by
  unfold integrand
  by_cases hx : 2*d ≤ s
  · rw [if_pos hx,reduced_eq hm hd hs]
    ring
  have hp := hd.1
  rw [if_neg hx,free_eq hd hs,flux_eq hs.1.1 (side hd hs t y).1,K]
  field_simp
  ring

theorem vertical_eq (hm : m = 2 ∨ m = 3) (hd : d ∈ Ioc 0 Real.pi)
    (hs : Regular d s) (t b : ℝ) :
    inner m d s b t = d^2 * vertical m d t s b := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=b/s)
    (fun y => weight m y * K m d t s y) s
  rw [smul_eq_mul,mul_zero,mul_div_cancel₀ b hs.1.1.ne'] at he
  rw [Sector.inner,← he,vertical,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ => integrand_eq hm hd hs _ _

theorem trace_eq (hm : m = 2 ∨ m = 3) (hf : Measurable F) (hc : Cap F a b)
    (hd : d ∈ Ioc 0 Real.pi) :
    Low.traceF m F d = total m F d / (4*Real.pi*endpointWeight d) := by
  have he : (∫ s, inner m d s (F s) (F d) ∂μ) = d^2 * total m F d := by
    rw [total,← integral_const_mul]
    exact integral_congr_ae ((regular_ae d).mono fun _ hs => vertical_eq hm hd hs _ _)
  rw [Low.traceF,H_eq (by omega : 1 ≤ m) (Ioc_subset_Icc_self hd) (hc d hd).1 hf hc,
    he,Low.den]
  have hp := hd.1
  have hq : 0 < endpointWeight d := zero_lt_one.trans_le
    (endpointWeight_ge_one ⟨d,hd.1.le,hd.2⟩ hd.1)
  field_simp
  ring

end
end VortexM2.Pivot
