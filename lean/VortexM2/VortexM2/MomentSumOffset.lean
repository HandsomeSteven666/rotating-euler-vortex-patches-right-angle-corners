import VortexM2.MomentSumCut
import VortexM2.LogFitMatch

open Set MeasureTheory Filter
namespace VortexM2.MomentSum
noncomputable section
open Fine (scale scale_pos)
open GlobalQ (tol tp Grid point place)
variable {a b h p s t u v x y : ℝ} {F : ℝ → ℝ} {C : ℕ → ℤ}
variable {m k w i n j : ℕ}

open GlobalQ (pic readLog)
variable {H : Wall.Poly}

def offset (H : Wall.Poly) : ℤ :=
  261*(LogFit.logTwo:ℤ) - scale - Polar.logNat pic - endpoint H

theorem log_pi : |Real.log Real.pi - readLog pic| ≤ 9*tol := by
  exact GlobalQ.read_error Real.pi_pos (Real.pi_lt_four.le.trans (by norm_num))
    (GlobalQ.pic_bound.trans (by
      linarith only [tp,mul_lt_mul_of_pos_left Real.pi_gt_three tp]))

theorem read_pi : readLog pic = (Polar.logNat pic:ℝ)/scale - 384*Real.log 2 := by
  have h : Real.log (scale:ℝ) = 384 * Real.log 2 := by
    rw [Fine.scale,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    norm_num
  rw [readLog,h]

theorem log_two : |Real.log 2 - (LogFit.logTwo:ℝ) / scale| ≤ 6/scale := by
  rw [LogFit.logTwo_eq]
  exact LogFit.two_error

def constant (H : Wall.Poly) : ℝ := Real.log Tail.cut - Real.log Bridge.R - 1 +
    Real.log 2 - Real.log Real.pi - Density.endpoint H (centerZ Tail.cut)

theorem offset_cost (hm : H.length ≤ 32) (hh : Hol.short H) :
    |constant H - (offset H:ℝ)/scale| ≤ 1/2^196 := by
  have ht : Real.log Tail.cut = -64 * Real.log 2 := by
    rw [Tail.cut,Real.log_zpow]
    push_cast
    rfl
  have hr : Real.log Bridge.R = 60 * Real.log 2 := by
    rw [Bridge.R,Real.log_pow]
    norm_num
  have he : constant H - (offset H:ℝ)/scale =
      261*(Real.log 2-(LogFit.logTwo:ℝ)/scale) - (Real.log Real.pi-readLog pic) -
        (Density.endpoint H (centerZ Tail.cut)-(endpoint H:ℝ)/scale) := by
    rw [constant,ht,hr,offset,read_pi]
    push_cast
    simp only [sub_div,div_self scale_pos.ne']
    ring
  rw [he]
  have hh' : |261*(Real.log 2-(LogFit.logTwo:ℝ)/scale)| ≤ 261*(6/scale) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<261)]
    exact mul_le_mul_of_nonneg_left log_two (by norm_num)
  exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add hh' log_pi)) (endpoint_cost hm hh)).trans (by norm_num [scale,GlobalQ.tol]))

end
end VortexM2.MomentSum
