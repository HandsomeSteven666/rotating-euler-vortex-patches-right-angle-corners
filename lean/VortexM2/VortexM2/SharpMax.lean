import VortexM2.SharpSmooth

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def crestValue (v : ℝ) := arc (peak v+1) v - arc (1-peak v) v - 2*arc (peak v) v
def slopeValue (v : ℝ) := bend (peak v+1) v - bend (1-peak v) v - 2*bend (peak v) v

abbrev Near := Icc (0:ℝ) (3/5)

theorem peak_range (hv : v ∈ Near) : peak v ∈ Icc (707/1000) (93/100) := by
  have h := pow_le_pow_left₀ hv.1 hv.2 2
  constructor <;> nlinarith [peak_sq v,peak_pos v]

theorem crest_eq (hv : v ∈ Near) (h : 0 < v) :
    crestValue v = flat (peak v) v 1 := by
  have hp := peak_pos v
  have hb := (peak_range hv).2
  rw [crestValue,arc_eq (by linarith) h,arc_eq (by linarith) h,arc_eq hp h,flat,
    show peak v - 1 = -(1-peak v) by ring,arc_neg]
  ring

theorem stationary (hv : v ∈ Near) :
    ray v (peak v+1) + ray v (1-peak v) = 2*ray v (peak v) := by
  have hp := peak_pos v
  have hb : 0 < 1-peak v := by linarith [(peak_range hv).2]
  unfold ray
  rw [← Real.log_mul (by positivity) (by positivity),
    ← show (↑(2:ℕ):ℝ) = 2 by norm_num,← Real.log_pow]
  congr 1
  push_cast
  linarith only [peak_sq v]

theorem crest_deriv (hv : v ∈ Near) : HasDerivAt crestValue (slopeValue v) v := by
  have hp := peak_pos v
  have hb : 0 < 1-peak v := by linarith [(peak_range hv).2]
  have i := arc_deriv ((peak_deriv v).add_const 1) (show 0 < peak v+1 by positivity)
  have j := arc_deriv ((peak_deriv v).const_sub 1) hb
  have k := arc_deriv (peak_deriv v) hp
  unfold crestValue slopeValue
  convert (i.sub j).sub (k.const_mul 2) using 1
  linarith only [congrArg (fun x => v/peak v*x) (stationary hv)]

end
end VortexM2.Sharp
