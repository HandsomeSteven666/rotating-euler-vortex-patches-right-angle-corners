import VortexM2.NearQuadAnti

open Set MeasureTheory Filter
namespace VortexM2.NearQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

structure Region (c : ℝ) (U : ℂ) : Prop where
  lo : Window.gap ≤ c
  hi : c ≤ 8
  sep : Window.gap ≤ |c-1|
  mid : ‖U-c‖ ≤ 5/8*c
  side : ‖U-c‖ ≤ 5/8*|c-1|

theorem Region.pos (h : Region c U) : 0 < c := Window.gi.trans_le h.lo

theorem Region.real (h : Region c U) : 3/8*c ≤ U.re := by
  have he := (Complex.abs_re_le_norm _).trans h.mid
  rw [Complex.sub_re,Complex.ofReal_re,abs_le] at he
  linarith only [he.1]

theorem Region.slit (h : Region c U) : U ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl ((mul_pos (by norm_num) h.pos).trans_le h.real))

theorem Region.size (h : Region c U) : ‖U‖ ≤ 13/8*c := by
  have he := norm_add_le (U-c) (c:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.pos] at he
  linarith only [he,h.mid]

theorem Region.below (h : Region c U) : Window.gap/4 ≤ ‖U‖ := by
  exact (div_le_div_of_nonneg_right h.lo (by norm_num : (0:ℝ) ≤ 4)).trans
    (le_trans (by linarith only [h.real,h.pos] : c/4 ≤ U.re) (Complex.re_le_norm _))

theorem Region.log_bound (h : Region c U) : ‖Complex.log U‖ ≤ 48 := by
  have h1 : (2:ℝ)⁻¹ ^ 50 ≤ ‖U‖ := le_trans (by norm_num [Window.gap]) h.below
  have h2 : ‖U‖ ≤ (2:ℝ)^4 := by linarith only [h.size,h.hi]
  have hl := Real.log_le_log (by positivity) h1
  have hu := Real.log_le_log ((by positivity : (0:ℝ)<2⁻¹ ^ 50).trans_le h1) h2
  rw [Real.log_pow,Real.log_inv] at hl
  rw [Real.log_pow] at hu
  push_cast at hl hu
  exact (Hol.log_bound _ (b:=44) (by
    rw [abs_le];constructor <;> linarith only [hl,hu,Real.log_two_lt_d9])).trans (by norm_num)

theorem Region.log_product (h : Region c U) : ‖U‖ * ‖Complex.log U‖ ≤ 14*‖U-1‖ := by
  have hp : 0 < ‖U‖ := lt_of_lt_of_le (div_pos Window.gi (by norm_num)) h.below
  have he := complexLog_lipschitz_halfPlane (c:=‖U‖/14) (x:=1) (y:=U) (by positivity)
    (by rw [Complex.one_re];linarith only [h.size,h.hi])
    (by linarith only [h.size,h.real,h.pos])
  rw [Complex.log_one,sub_zero,inv_div,div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm] at he
  exact he

end
end VortexM2.NearQuad
