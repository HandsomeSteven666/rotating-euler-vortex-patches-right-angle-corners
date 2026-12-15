import VortexM2.PivotKernel
import VortexM2.ClipSmooth

open Set MeasureTheory Filter
namespace VortexM2.Pivot
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

def cell (d x v : ℝ) := 2*((Real.sinh (v/2)/d)^2+(Real.sin (x/2)/d)^2)
def capped (d x v r : ℝ) := max (cell d x v) (Clip.limit (r/d))

def close (d r p t s y : ℝ) :=
  2*t - Real.log (capped d (s-d) (t-y) r * capped d (s+d) (t-y) r / (capped d s y p)^2)

theorem cell_eq (hd : 0 < d) (x v : ℝ) : cell d x v = kernelN x v / d^2 := by
  have ha := Real.cosh_two_mul (v/2)
  have hb := Real.cos_two_mul (x/2)
  rw [show 2*(v/2)=v by ring] at ha
  rw [show 2*(x/2)=x by ring] at hb
  rw [cell,kernelN]
  field_simp
  linarith only [ha,hb,Real.cosh_sq (v/2),Real.sin_sq_add_cos_sq (x/2)]

theorem capped_eq (hd : 0 < d) (x v r : ℝ) :
    capped d x v r = max (kernelN x v) (Clip.limit r)/d^2 := by
  have ha : Clip.limit (r/d) = Clip.limit r/d^2 := by
    rw [Clip.limit,Clip.limit,div_pow,mul_div_assoc]
  rw [capped,cell_eq hd,ha]
  rcases le_total (kernelN x v) (Clip.limit r) with h|h
  · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h (sq_nonneg d))]
  rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h (sq_nonneg d))]

theorem close_eq (hd : 0 < d) (hr : 0 < r) (hp : 0 < p) (s t y : ℝ) :
    close d r p t s y = Clip.kernel d r p t s y := by
  have hm (x : ℝ) : 0 < max x (Clip.limit r) :=
    lt_of_lt_of_le (by unfold Clip.limit;positivity) (le_max_right _ _)
  have hn : 0 < max (kernelN s y) (Clip.limit p) :=
    lt_of_lt_of_le (by unfold Clip.limit;positivity) (le_max_right _ _)
  rw [close,capped_eq hd,capped_eq hd,capped_eq hd,Clip.kernel,kernelDminus,kernelDplus]
  have hh (a b c : ℝ) : a/d^2*(b/d^2)/(c/d^2)^2 = a*b/c^2 := by
    by_cases hc : c = 0
    · simp [hc]
    field_simp
    ring
  change 2*t-Real.log (max (kernelN (s-d) (t-y)) (Clip.limit r)/d^2 *
    (max (kernelN (s+d) (t-y)) (Clip.limit r)/d^2) / _) = _
  rw [hh,Real.log_div (mul_pos (hm _) (hm _)).ne' (by positivity),
    Real.log_mul (hm _).ne' (hm _).ne',Real.log_pow,Nat.cast_ofNat]
  unfold kernelN
  ring

end
end VortexM2.Pivot
