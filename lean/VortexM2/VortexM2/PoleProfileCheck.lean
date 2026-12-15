import VortexM2.LongArcFour
import VortexM2.LayerBands

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

open Wall

def bottomTest (p : Poly) := Wall.add [10731*unit,7771*unit]
  (Wall.add (Wall.mul (-10000) p) (0 :: Wall.mul (-10000) p))

def topTest (p : Poly) := Wall.add [-10389*unit,0,-31167*unit,-14058*unit]
  (Wall.add (Wall.mul 10000 p)
    (0 :: 0 :: Wall.add (Wall.mul 30000 p) (0 :: Wall.mul 20000 p)))

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem bottom_ok :
    Layer.cells (Wall.mul (-1) (bottomTest (Arc.factor (a4.take 20)))) ((-(0:ℤ))*tick) 12 4 8 =
      true := by decide +kernel

theorem top_ok :
    Wall.scan (Wall.mul (-1) (topTest (Arc.factor (a4.take 20)))) ((-(0:ℤ))*tick) 12 12 =
      true := by decide +kernel

theorem bottom_eval {p : Poly} (h : P (bottomTest p) z ≤ 0) :
    10731+7771*z ≤ 10000*P p z*(1+z) := by
  simp only [P,bottomTest,sum_val,mul_val,val] at h
  unfold P
  norm_num [unit] at h ⊢
  linarith only [h]

theorem top_eval {p : Poly} (h : P (topTest p) z ≤ 0) :
    10000*P p z*(1+3*z^2+2*z^3) ≤ 10389*(1+3*z^2+2*z^3)-6720*z^3 := by
  simp only [P,topTest,sum_val,mul_val,val] at h
  unfold P
  norm_num [unit] at h ⊢
  linarith only [h]

#print axioms bottom_ok
#print axioms top_ok

end
end VortexM2.Pole
