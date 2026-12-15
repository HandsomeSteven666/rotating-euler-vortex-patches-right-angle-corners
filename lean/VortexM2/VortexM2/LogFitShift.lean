import VortexM2.LogFitSpan
import VortexM2.FineParam
import VortexM2.FineDefect

open Set MeasureTheory Filter
namespace VortexM2.LogFit
noncomputable section
open Finset
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i : Fin 32} {k n a' b' : ℕ}
open Fine (scale scale_pos)
open Block
open Window (gap node)
variable {c : Block}
open Bridge (R)

open Bridge (shift)
variable {j : ℕ}

theorem safe (hz : z ∈ Ioc (0:ℝ) (1/127)) (hy : y ≤ 43) :
    13/20 ≤ 1-z*y ∧ shift z y ∈ Ioc (0:ℝ) (1/80) := by
  have hd : 13/20 ≤ 1-z*y := by
    linarith only [mul_le_mul_of_nonneg_left hy hz.1.le, hz.2]
  have hp : 0 < 1-z*y := by linarith only [hd]
  exact ⟨hd,div_pos hz.1 hp,(div_le_iff₀ hp).mpr (by linarith only [hd,hz.2])⟩

theorem shift_error (hz : z ∈ Ioc (0:ℝ) (1/127)) (ht : t ∈ Ioc (0:ℝ) (1/127))
    (hx : x ≤ 43) (hy : y ≤ 43) (he : |z-t| ≤ 1/2^384) (hf : |x-y| ≤ 1/2^375) :
    |shift z x - shift t y| ≤ 1/2^380 := by
  have ha := (safe hz hx).1
  have hb := (safe ht hy).1
  have hp : 0 < 1-z*x := by linarith only [ha]
  have hq : 0 < 1-t*y := by linarith only [hb]
  have hnum := (abs_add_le (z-t) (z*t*(x-y))).trans (add_le_add he
    (show |z*t*(x-y)| ≤ (1/127)*(1/127)*(1/2^375) by
      rw [abs_mul, abs_of_pos (mul_pos hz.1 ht.1)]
      exact mul_le_mul (mul_le_mul hz.2 ht.2 ht.1.le (by norm_num)) hf
        (abs_nonneg _) (by norm_num)))
  have heq : shift z x - shift t y = ((z-t)+z*t*(x-y))/((1-z*x)*(1-t*y)) := by
    rw [shift,shift,div_sub_div _ _ hp.ne' hq.ne']
    ring
  rw [heq, abs_div, abs_of_pos (mul_pos hp hq)]
  rw [div_le_iff₀ (mul_pos hp hq)]
  refine hnum.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul ha hb (by norm_num) hp.le) (by positivity)))
  norm_num

theorem param_mem (hj : j < 176) : Fine.param j ∈ Ioc (0:ℝ) (1/127) := by
  have ht : 0 < Fine.zi j := (Fine.gridCheck ⟨j,hj⟩).1
  exact ⟨div_pos (by exact_mod_cast ht) scale_pos,
    (Fine.param_bounds hj).1.trans (Hol.param_mem (Hol.interior hj)).2⟩

theorem physical (hk : k < count c) (i : Fin 32) : Hol.Regular (point c k i) :=
  regular hk (Fine.exact_mem i)

theorem log_top (hk : k < count c) (i : Fin 32) : Real.log (point c k i) ≤ 42 := by
  have hh := (physical hk i).mem
  exact (Real.log_le_log (Window.gi.trans_le hh.1) hh.2).trans Bridge.logR

theorem code_top (hk : k < count c) (i : Fin 32) : approxLog c k i ≤ 43 := by
  have hh := (abs_le.mp (log_small hk i)).1
  linarith only [hh, log_top hk i, show (1:ℝ)/2^375 ≤ 1 by norm_num]

end
end VortexM2.LogFit
