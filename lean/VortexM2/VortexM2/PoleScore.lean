import VortexM2.PolePair
import VortexM2.PoleLog

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def centerCost (x : ℝ) := 1846/1000+107/100*x^2+19/100*x^4
def rimCost (x : ℝ) :=
  927/1000+5747/1000*x-12357/1000*x^2+14062/1000*x^3-5237/1000*x^4

def score (k x : ℝ) :=
  light x*((2876/1000+num x-cap k x)*(12+4*cap k x)+3*(cap k x)^2)
def model (k x : ℝ) := 2876/1000+num x-bound (cap k x)

theorem scale_score (h : z*(12+4*cap k x) ≤ score k x) : z ≤ light x*model k x := by
  have hp : 0 < 12+4*cap k x := by linarith only [cap_nonneg k x]
  apply le_of_mul_le_mul_right _ hp
  apply h.trans_eq
  unfold score model bound
  field_simp
  ring

theorem raw (hd : d ∈ CapArc) (hs : Regular d s) (hk : k ∈ Icc 0 (106/100))
    (h : Bound k s d) : turn 0 d s + model k (coord s) ≤
      kernelW d (center d) s (center s) := by
  obtain ⟨hl,hr⟩ := gaps hd hs
  have hn : 0 ≤ lift d s := sub_nonneg.mpr (Real.one_le_cosh _)
  have he := log_two (div_nonneg hn hl.le) (div_nonneg hn hr.le) (combine hd hs hk h)
  unfold lift at he
  rw [← log_one hl, ← log_one hr] at he
  rw [turn,model]
  change _ ≤ 2*center d+2*Real.log (kernelN s (center s)) -
    Real.log (kernelN (s-d) (center d-center s)) - Real.log (kernelN (s+d) (center d-center s))
  linarith only [he,twice hd,num_le hs.1]

theorem final_point (hd : d ∈ CapArc) (hs : Regular d s) (hk : k ∈ Icc 0 (106/100))
    (h : Bound k s d) (hz : 0 ≤ z) (hw : z*(12+4*cap k (coord s)) ≤ score k (coord s)) :
    density s * turn 0 d s + z ≤ density s * kernelW d (center d) s (center s) := by
  have hh := scale_score hw
  have hm := nonneg_of_mul_nonneg_right (hz.trans hh)
    (show 0 < light (coord s) by unfold light; positivity)
  have i := hh.trans (mul_le_mul_of_nonneg_right (weight_bounds hs.1).1 hm)
  linarith only [i,mul_le_mul_of_nonneg_left (raw hd hs hk h)
    (show 0 ≤ density s from (Vertical.wpos 4 (center s)).le)]

end
end VortexM2.Pole
