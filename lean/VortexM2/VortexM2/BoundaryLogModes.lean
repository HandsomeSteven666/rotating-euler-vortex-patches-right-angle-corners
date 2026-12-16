import VortexM2.BoundaryLogCombine

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

def width (m : ℕ) (h : ℝ) := h/(4*m)

def modes (m : ℕ) (F : ℝ → ℝ) (h s : ℝ) (j : ℕ) :=
  ∑ k ∈ Finset.range m, (mode (width m h) (polarUnit (Orbit.angle m k s)) (rad m (F s)) j).re

def moment (m : ℕ) (F : ℝ → ℝ) (h : ℝ) (j : ℕ) :=
  ∫ s in Ioi h, modes m F h s j ∂phaseMeasure

theorem width_pos (hm : 1 ≤ m) (hh : 0 < h) : 0 < width m h :=
  div_pos hh (mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < m)))

theorem unit_bound (hm : 1 ≤ m) (hd : 0 < d) (ht : 0 ≤ t) (hb : t ≤ 5*d) :
    ‖unitStep (width m (96*d)) (mfoldPolarPoint m d t)‖ ≤ 1/4 := by
  have hp := width_pos hm (mul_pos (by norm_num : (0:ℝ) < 96) hd)
  rw [unitStep,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp]
  exact (step_le m hd.le ht hb).trans_eq (by unfold width;simp only [div_eq_mul_inv,mul_inv_rev];ring)

theorem mode_le (hm : 1 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (hh : 0 < h) (hl : h ≤ s)
    (hr : 0 ≤ r) (k j : ℕ) :
    |(mode (width m h) (polarUnit (Orbit.angle m k s)) r j).re| ≤ 1 := by
  have hk := (div_le_div_of_nonneg_right hl
    (show 0 ≤ 4*(m:ℝ) by positivity)).trans (separation hm hs k hr)
  have hp := width_pos hm hh
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [mode,norm_mul,norm_pow,polarUnit_norm,one_pow,one_mul,norm_pow]
  apply pow_le_one₀ (norm_nonneg _)
  rw [pole,norm_div,norm_mul,polarUnit_norm,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp]
  exact (div_le_one (hp.trans_le hk)).mpr hk

theorem modes_le (hm : 1 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (hh : 0 < h) (hl : h ≤ s)
    (F : ℝ → ℝ) (j : ℕ) : |modes m F h s j| ≤ m := by
  unfold modes
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun k _ => mode_le hm hs hh hl (r:=rad m (F s)) (Real.exp_pos _).le k j)).trans ?_)
  simp

end
end VortexM2.BoundaryLog
