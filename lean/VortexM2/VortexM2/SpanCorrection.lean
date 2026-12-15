import VortexM2.SpanPair
import VortexM2.SpanBand
import VortexM2.AxisCorrection

open Set MeasureTheory Filter
namespace VortexM2.Span
noncomputable section
open Sector Axis
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

def small_cost (C : ℝ → ℝ) := Integrable C phaseMeasure ∧ (∫ s, |C s| ∂phaseMeasure) ≤ 1/40

theorem tiny (hd : d ∈ range) : 48*d*2184000 ≤ 1/40 :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd.2 (by norm_num)) (by norm_num)).trans
    (by norm_num)

theorem active (hd : d ∈ range) : Dozen.blend d = fun s => Dozen.hat 0 d * Dozen.q 0 s := by
  have hp := hd.1
  have hh : 12 * Dozen.coord d ≤ 1 := by
    rw [Dozen.coord,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [small (include_range hd)]
  have he (j : ℕ) (hj : 1 ≤ j) : Dozen.step d j = 0 := by
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    rw [Dozen.step,max_eq_left (sub_nonpos.mpr (hh.trans hj')),min_eq_right zero_le_one]
  funext s
  unfold Dozen.blend
  refine Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) ?_
  intro i _ hi
  have h : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (fun hc => hi (Fin.ext hc))
  rw [Dozen.hat,he _ h,he _ (by omega),sub_self,zero_mul]

theorem blend (hf : Ridge.Data Scalar.old) (hd : d ∈ range) : small_cost (Dozen.blend d) := by
  have hh : Integrable (Dozen.q 0) phaseMeasure ∧
      (∫ s, |Dozen.q 0 s| ∂phaseMeasure) ≤ 2184000 := mixed_bound (by decide) hf size2
  have hu : Dozen.hat 0 d ≤ 48*d :=
    (Finset.single_le_sum (f:=fun i => Dozen.hat i d)
      (fun i _ => Dozen.hat_pos i d) (Finset.mem_univ 0)).trans (hats hd.1)
  rw [active hd]
  refine ⟨hh.1.const_mul (Dozen.hat 0 d),?_⟩
  simp_rw [abs_mul,abs_of_nonneg (Dozen.hat_pos 0 d),integral_const_mul]
  exact (mul_le_mul hu hh.2 (integral_nonneg fun _ => abs_nonneg _)
    (mul_nonneg (by norm_num) hd.1.le)).trans (tiny hd)

theorem single (hf : Ridge.Data Solo.F) (hd : d ∈ range) : small_cost (Clip.single d) := by
  have hh : Integrable Solo.q phaseMeasure ∧ (∫ s, |Solo.q s| ∂phaseMeasure) ≤ 2184000 :=
    mixed_bound (by decide) hf size3
  have hp := hd.1
  have hu : |Solo.u d| ≤ 48*d := by
    rw [Solo.u,abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    linarith only [hp,sq_nonneg d]
  refine ⟨hh.1.const_mul (Solo.u d),?_⟩
  simp_rw [Clip.single,abs_mul,integral_const_mul]
  exact (mul_le_mul hu hh.2 (integral_nonneg fun _ => abs_nonneg _) (by positivity)).trans (tiny hd)

end
end VortexM2.Span
