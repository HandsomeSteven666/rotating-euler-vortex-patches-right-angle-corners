import VortexM2.RidgeFrame

open Set MeasureTheory
namespace VortexM2.Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)
local notation "U" => (unit:ℝ)
local notation "L" => (base:ℝ)
variable {D S : Box} {c k : ℝ}

def coord (s : ℝ) := P * (1-Real.cos s)
def val (y : ℝ) := P * Real.exp (-y)
theorem val_pos (y : ℝ) : 0 < val y := mul_pos pp (Real.exp_pos _)

theorem sq_id (s : ℝ) : sq (coord s) = P^2 * Real.sin s ^ 2 := by
  rw [sq,coord,Real.sin_sq]
  ring

theorem N_id (s y : ℝ) : N (coord s) (val y) = 2 * val y * P * kernelN s y := by
  unfold N coord val kernelN
  rw [Real.cosh_eq,Real.exp_neg]
  field_simp
  ring

theorem H_id (d t s y : ℝ) :
    H (coord d) (val t) (coord s) (val y) = 2 * val t * val y * P^2 * mid d t s y := by
  unfold H cross coord val mid
  rw [Real.cosh_eq,Real.exp_neg (t-y),Real.exp_sub,Real.exp_neg,Real.exp_neg]
  field_simp
  ring

theorem target_id (d t s y : ℝ) (hn : 0 < kernelN s y) :
    target d t s y = H (coord d) (val t) (coord s) (val y) / (P^2*N (coord s) (val y)) := by
  rw [target,H_id,N_id,val,val]
  have hp := pp
  field_simp
  ring

theorem boost_id (d t s y : ℝ) (hm : 0 < mid d t s y) :
    (Real.sin s * Real.sin d / mid d t s y)^2 =
      4*(val t)^2*(val y)^2*sq (coord d)*sq (coord s) /
        (H (coord d) (val t) (coord s) (val y))^2 := by
  rw [H_id,sq_id,sq_id]
  have hp := pp
  have hv := val_pos t
  have hw := val_pos y
  field_simp
  ring

end
end VortexM2.Ridge
