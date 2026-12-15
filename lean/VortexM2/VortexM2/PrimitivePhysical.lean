import VortexM2.PrimitiveFlux

open Set MeasureTheory Filter
namespace VortexM2.Primitive
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

def physical (m : ℕ) (d t s b : ℝ) :=
  2*block m s 0 b - block m (s-d) t b - block m (s+d) t b -
    2*height m t*fluxCol m s b

theorem physical_eq (hm : 1 ≤ m) (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s)
    (t b : ℝ) : inner m d s b t = physical m d t s b := by
  obtain ⟨ha,hb,hc⟩ := regular_cos_angles (Ioc_subset_Icc_self hd) hs.1 hs.2.1 hs.2.2
  have ha' := (((weight_cont m).mul (poly_cont ha 0)).intervalIntegrable (μ := volume) 0 b).const_mul (2:ℝ)
  have hb' := ((weight_cont m).mul (poly_cont hb t)).intervalIntegrable (μ := volume) 0 b
  have hc' := ((weight_cont m).mul (poly_cont hc t)).intervalIntegrable (μ := volume) 0 b
  have hf := ((Tail.mass_cont m ha).intervalIntegrable (μ := volume) 0 b).const_mul (2*height m t)
  rw [Sector.inner,physical,← block_eq hm ha,← block_eq hm hb,← block_eq hm hc,
    ← flux_col hm ha,Tail.base,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub ha' hb',
    ← intervalIntegral.integral_sub (ha'.sub hb') hc',
    ← intervalIntegral.integral_sub ((ha'.sub hb').sub hc') hf]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [K,wave,Tail.mass]
  ring

def total (m : ℕ) (G : ℝ → ℝ) (d : ℝ) :=
  (∫ s, physical m d (G d) s (G s) ∂phaseMeasure) / d^2

theorem total_eq (hm : m = 2 ∨ m = 3) (hd : d ∈ Ioc 0 Real.pi) (G : ℝ → ℝ) :
    Pivot.total m G d = total m G d := by
  rw [total,eq_div_iff (pow_ne_zero _ hd.1.ne'),mul_comm,Pivot.total,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [regular_ae d] with s hs
  rw [← Pivot.vertical_eq hm hd hs,physical_eq (by omega : 1 ≤ m) hd hs]

end
end VortexM2.Primitive
