import VortexM2.PolarSteps
import VortexM2.PolarDelta

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}

def gap := (1:ℝ)/2^214

theorem add_cost {u v w : ℕ} (hv : w = u+v)
    (ha : |x - (u:ℝ)/scale| ≤ k*(1/2^222))
    (hb : |y-x - (v:ℝ)/scale| ≤ 1/2^222) :
    |y - (w:ℝ)/scale| ≤ ((k+1:ℕ):ℝ)*(1/2^222) := by
  have hh := (abs_add_le _ _).trans (add_le_add ha hb)
  rw [hv,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  rw [add_mul,one_mul]
  convert hh using 2
  ring

theorem grid_error (hk : k ≤ 256) :
    |Real.log (1+fraction k) - (logBase k:ℝ)/scale| ≤ gap ∧
    |Real.arctan (fraction k) - (angBase k:ℝ)/scale| ≤ gap := by
  have hh : |Real.log (1+fraction k) - (logBase k:ℝ)/scale| ≤ k*(1/2^222) ∧
      |Real.arctan (fraction k) - (angBase k:ℝ)/scale| ≤ k*(1/2^222) := by
    induction k with
    | zero => simp [fraction,origin.1,origin.2]
    | succ k ih =>
      have hp := steps (k:=k) (by omega)
      obtain ⟨hl,ha⟩ := ih (by omega)
      exact ⟨add_cost hp.1 hl (log_step k), add_cost hp.2 ha (angle_step k)⟩
  have hu : (k:ℝ)*(1/2^222) ≤ gap := by
    have ht : (k:ℝ) ≤ 256 := by exact_mod_cast hk
    exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans (by norm_num [gap])
  exact ⟨hh.1.trans hu,hh.2.trans hu⟩

theorem pi_error :
    |Real.pi/2 - ((2*angBase 256:ℕ):ℝ)/scale| ≤ 1/2^213 := by
  have h := (grid_error (k:=256) le_rfl).2
  rw [show fraction 256 = 1 by norm_num [fraction],Real.arctan_one] at h
  push_cast
  rw [show Real.pi/2 - 2*(angBase 256:ℝ)/scale =
    2*(Real.pi/4 - (angBase 256:ℝ)/scale) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num [gap])

end
end VortexM2.Polar
