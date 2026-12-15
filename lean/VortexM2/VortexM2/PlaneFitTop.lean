import VortexM2.PlaneFitEdge

open Set MeasureTheory Filter
namespace VortexM2.PlaneFit
noncomputable section
open LogFit
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Window (gap gi)
open Bridge (R rp big Frame shift P2 P3)
open Primitive (logAnti moved plane)
variable {q h w f g l : ℝ} {c : Block} {i : Fin 32} {j k : ℕ}
variable {P G : ℝ → ℝ} {Y : ℝ}
variable {Q : ℕ → ℝ}
variable {H : Wall.Poly}
open Fine (scale scale_pos)

def logTop : ℤ := 60 * logTwo
def top (j : ℕ) : ℝ := (shiftCode (Fine.zi j) logTop:ℝ) / scale

theorem log_top_err : |Real.log R - (logTop:ℝ) / scale| ≤ 1/2^375 := by
  rw [R,Real.log_pow, logTop,logTwo_eq]
  push_cast
  rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<60)]
  exact (mul_le_mul_of_nonneg_left two_error (by norm_num)).trans (by norm_num [scale])

theorem log_limit : (logTop:ℝ) / scale ≤ 43 := by
  have he := log_top_err
  rw [abs_sub_comm] at he
  have ht := sub_le_iff_le_add.mp ((le_abs_self _).trans he)
  exact ht.trans ((add_le_add (by norm_num : (1:ℝ)/2^375 ≤ 1) Bridge.logR).trans (by norm_num))

theorem top_error (hj : j < 176) : |shift (zeta j) (Real.log R) - top j| ≤ 1/2^379 := by
  have ha := shift_error (zeta_mem hj) (param_mem hj) (Bridge.logR.trans (by norm_num))
    log_limit (zeta_error hj) log_top_err
  have hb : |shift (Fine.param j) ((logTop:ℝ)/scale) - top j| ≤ 1/scale :=
    shift_round (z:=Fine.zi j) (param_mem hj) log_limit
  exact (abs_sub_le _ _ _).trans ((add_le_add ha hb).trans (by norm_num [scale]))

theorem exact_top (hj : j < 176) :
    shift (zeta j) (Real.log R) ∈ Icc (0:ℝ) (1/44) := by
  have h := Bridge.shift_range (zeta_mem hj) (le_refl (Real.log R))
  exact ⟨h.1.le, h.2.trans (by norm_num)⟩

theorem top_mem (hj : j < 176) : top j ∈ Icc (0:ℝ) (1/44) := by
  have h := Bridge.shift_range (zeta_mem hj) (le_refl (Real.log R))
  refine ⟨by unfold top; positivity, ?_⟩
  linarith only [h.2, (abs_le.mp (top_error hj)).1, show (1:ℝ)/2^379 ≤ 1/100 by norm_num]

set_option maxRecDepth 16000 in
theorem min_grid : ∀ j : Fin 176, scale ≤ 2^32 * Fine.zi j := by
  decide +kernel

theorem param_lower (hj : j < 176) : 1/2^32 ≤ Fine.param j := by
  rw [Fine.param, div_le_div_iff₀ (by norm_num) scale_pos, one_mul, mul_comm (Fine.zi j:ℝ)]
  exact_mod_cast min_grid ⟨j,hj⟩

end
end VortexM2.PlaneFit
