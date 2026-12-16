import VortexM2.BoundaryLogCauchy

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

def part (c : ℂ) (x : ℝ) := (cap (c * polarUnit x)).re

theorem curve_cont (hc : ‖c‖ ≤ 1) : Continuous (fun x => cap (c * polarUnit x)) := by
  have hh : Continuous (fun x => c * polarUnit x) := continuous_const.mul polarUnit_continuous
  refine continuous_iff_continuousAt.mpr (fun s => ?_)
  have he : ‖c * polarUnit s‖ ≤ 1 := by rw [norm_mul,polarUnit_norm,mul_one];exact hc
  exact (cap_cont he).comp (f:=fun x => c*polarUnit x) hh.continuousAt

theorem part_cont (hc : ‖c‖ ≤ 1) : Continuous (part c) :=
  Complex.continuous_re.comp (curve_cont hc)

theorem part_mean (hc : ‖c‖ ≤ 1) : (∫ s in (0:ℝ)..2*Real.pi, part c s) = 0 := by
  have ht := Complex.reCLM.intervalIntegral_comp_comm ((curve_cont hc).intervalIntegrable
    (μ:=volume) 0 (2*Real.pi))
  rw [avg hc,map_zero] at ht
  exact ht

theorem reflect (hz : ‖z‖ ≤ 1) : (cap (conj z)).re = (cap z).re := by
  have hp : 0 ≤ (1-z).re := by
    rw [Complex.sub_re,Complex.one_re,sub_nonneg]
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hz)
  have hl := (Complex.arg_lt_pi_iff.mpr (Or.inl hp)).ne
  have he : cap (conj z) = conj (cap z) := by
    rw [cap,cap,map_mul,← map_one (starRingEnd ℂ),← map_sub,Complex.log_conj _ hl]
    simp
  rw [he,Complex.conj_re]

theorem folded (hr : |r| ≤ 1) (x : ℝ) :
    part (r:ℂ) (2*Real.pi-x) = part r x := by
  have he : polarUnit (2*Real.pi-x) = conj (polarUnit x) := by
    apply Complex.ext <;> simp [polarUnit,Real.cos_two_pi_sub,Real.sin_two_pi_sub]
  have hp : ‖(r:ℂ)*polarUnit x‖ ≤ 1 := by
    rwa [norm_mul,polarUnit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [part,he,← Complex.conj_ofReal r,← map_mul,reflect hp]
  simp only [Complex.conj_ofReal,part]

end
end VortexM2.BoundaryLog
