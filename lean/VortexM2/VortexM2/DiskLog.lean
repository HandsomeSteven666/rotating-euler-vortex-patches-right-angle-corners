import VortexM2.DiskShift

open Set MeasureTheory Filter
namespace VortexM2.Disk
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {G P : ℝ → ℝ} {Y M : ℝ} {A H : Poly} {X Z V T : ℂ}

abbrev span := Icc Window.gap R

theorem positive (hu : u ∈ span) : 0 < u := Window.gi.trans_le hu.1

theorem log_norm (hu : u ∈ span) : |Real.log u| ≤ 42 := by
  have he := Real.log_le_log Window.gi hu.1
  rw [Window.gap,one_div,Real.log_inv,Real.log_pow] at he
  push_cast at he
  rw [abs_le]
  exact ⟨by linarith only [he,Real.log_two_lt_d9],
    (Real.log_le_log (positive hu) hu.2).trans logR⟩

theorem log_product (hu : u ∈ span) : u * |Real.log u| ≤ 43 * |u-1| := by
  have hp := positive hu
  rcases le_total u 1 with he|he
  · rw [abs_of_nonpos (Real.log_nonpos hp.le he),abs_of_nonpos (sub_nonpos.mpr he)]
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hh
    have hf := mul_le_mul_of_nonneg_left hh hp.le
    rw [mul_sub,mul_inv_cancel₀ hp.ne'] at hf
    linarith only [hf,he]
  rw [abs_of_nonneg (Real.log_nonneg he),abs_of_nonneg (sub_nonneg.mpr he)]
  have hf := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (log_norm hu)) (sub_nonneg.mpr he)
  linarith only [hf,Real.log_le_sub_one_of_pos hp]

theorem log_range (hu : u ∈ span) : ‖(Real.log u:ℂ)‖ ≤ 48 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (log_norm hu).trans (by norm_num)

def sample (A : Poly) (u : ℝ) (Z : ℂ) := q A (shift Z (Real.log u))

theorem sample_holo (A : Poly) (hu : u ∈ span) (hz : parameter Z) :
    AnalyticAt ℂ (sample A u) Z :=
  (q_holo _ _).comp (f:=fun X => shift X (Real.log u)) (shift_holo hz (log_range hu))

theorem sample_le (ht : audit A = true) (hu : u ∈ span) (hz : parameter Z) :
    ‖sample A u Z - 1‖ ≤ 1/40 := q_error ht (shifted hz (log_range hu))

theorem sample_diff (ht : audit A = true) (hu : u ∈ span) (hz : parameter Z) :
    ‖sample A u Z - q A Z‖ ≤ 1/3584 * |Real.log u| := by
  have hv := log_range hu
  refine (q_diff ht (shifted hz hv) (in_region hz)).trans ?_
  have hh := shift_diff hz hv
  rw [Complex.norm_real,Real.norm_eq_abs] at hh
  linarith only [hh]

end
end VortexM2.Disk
