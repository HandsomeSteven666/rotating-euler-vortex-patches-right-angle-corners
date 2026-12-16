import VortexM2.BoundaryLogColumn
import VortexM2.MomentsConstants

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

variable {P : ℝ → ℝ}

def areaMean (m : ℕ) (F : ℝ → ℝ) :=
  Tail.rate m * ∫ s, Tail.base m s (F s) ∂phaseMeasure

theorem full_area (hm : 2 ≤ m) (hf : Bridge.Frame P F y) :
    Integrable (fun s => column m s (rad m (F s))) phaseMeasure ∧
    Tail.rate m * (∫ s, column m s (rad m (F s)) ∂phaseMeasure) = areaMean m F := by
  have hv := column_zero (by omega : 1 ≤ m)
  have hi := Tail.base_int m hf.meas hf.cap
  have he : (fun s => column m s (rad m (F s))) =ᵐ[phaseMeasure]
      (fun s => Tail.base m s (F s) + column m s 1) :=
    (regular_ae 0).mono fun _ hs => common_eq hm hs.1 _
  refine ⟨(hi.add hv.1).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add hi hv.1,hv.2,add_zero,areaMean]

theorem initial (m : ℕ) (hf : Bridge.Frame P F y) :
    |(∫ s, Tail.base m s (F s) ∂phaseMeasure) - Tail.momentA m F Tail.cut| ≤
      70*Tail.cut := by
  have ht := Bridge.cp
  have hi : IntervalIntegrable (fun s => Tail.base m s (F s)) volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr
      (Tail.base_int m hf.meas hf.cap)
  have hk := Tail.base_i m hf.meas hf.cap ht
  have hh := hi.trans hk.symm
  rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,Tail.momentA,
    ← intervalIntegral.integral_add_adjacent_intervals hh hk,add_sub_cancel_right]
  have hcost : (∫ s in (0:ℝ)..Tail.cut, (70:ℝ)) = 70*Tail.cut := by
    rw [intervalIntegral.integral_const,smul_eq_mul];ring
  rw [← hcost,intervalIntegral.integral_of_le ht.1.le,intervalIntegral.integral_of_le ht.1.le,
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((continuous_const (y:=(70:ℝ))).intervalIntegrable
    (μ:=volume) 0 Tail.cut).1
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=Tail.cut))] with s hs
  have hs' : s ∈ Ioc 0 Real.pi := ⟨hs.1,hs.2.trans ht.2⟩
  rw [Real.norm_eq_abs]
  exact Tail.base_bound m hs' ⟨(hf.cap s hs').1,(hf.cap s hs').2.2⟩

end
end VortexM2.BoundaryLog
