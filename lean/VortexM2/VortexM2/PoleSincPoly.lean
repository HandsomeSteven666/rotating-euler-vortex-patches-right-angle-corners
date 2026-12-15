import VortexM2.PoleTaylor

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def sec (x : ℝ) := 1+825/1000*x^2+42/100*x^4+26/100*x^6
def sinFactor (x : ℝ) := 1-x^2/6+x^4/120-x^6/5040

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def sine_polyData : Wall.Poly := [0,0,192956542968750000000000000000000000000000000,0,918950147948437500000000000000000000000000000,0,6874455281241385112312500000000000000000000000,0,-10262692144438689379470814419093750000000000000,0,4132534447031732222945906203723660545000000000,0,-803299247564789709739419032955368127746158200,0,90553850600137906544304444098434550225044485,0,-5714499925269896686298027324041485170886444,0,176219132916577136226292252788865508498868]

theorem sine_poly (hx : x ∈ Icc 0 (11/10)) :
    1 ≤ sec x * sinFactor (31416/20000*x)^2 := by
  have h : Wall.scan sine_polyData 0 10 11 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num at hx ⊢; exact hx)
  rw [Int.cast_zero] at hh
  have he : Wall.val sine_polyData x = 76293945312500000000000000000000000000000000000 * ((sec x * sinFactor (31416/20000*x)^2) - (1)) := by
    norm_num [sine_polyData,Wall.val,sec,sinFactor]
    ring
  linarith only [he,hh]

end
end VortexM2.Pole
