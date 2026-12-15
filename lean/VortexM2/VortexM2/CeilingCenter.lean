import VortexM2.CeilingAbsolute

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

open Wall
abbrev Zone := Ioc (0:ℝ) (1/100)
theorem phase (hd : d ∈ Zone) : d ∈ Ioc 0 Real.pi :=
  ⟨hd.1,by linarith [hd.2,Real.pi_gt_three]⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem local_check :
    scan (mul (-1) poly) (-13300*tick) 24 4 = true ∧
    scan (mul (-1) poly) (-18400*tick) 16 6 = true ∧
    Layer.cells (mul (-1) (mul (-1) poly)) (12200*tick) 24 3 1 = true := by
  decide +kernel

def prefix24 : List ℤ :=
  [-14790313680995317000000000000,4401185093081361000000000000,
   4266235159906460000000000000,-2293337042365729000000000000,
   -155636398604342640000000000,598713327808726440000000000,
   -228254460517946160000000000,-17006413786082470000000000,
   48706912377925330000000000,-23056542541798294000000000,
   9854176236773354000000000,-5527533974031986000000000,
   1032930170464816600000000,2595759675972287500000000,
   -3286988734710456000000000,1983360420296522400000000,
   -509699912941752200000000,-298553992903654080000000,
   509152890333408640000000,-421144743827228800000000,
   242283915160439360000000,-76221664479303760000000,
   -31986450547767435000000,75333261861954200000000]

theorem polynomial24 : Low.decode prefix24 = oldCoefficients.take 24 := by decide +kernel

def slopePoly24 := slopePoly (Arc.factor prefix24)
def price24 (j : ℕ) : ℚ := |oldCoefficients.getD (24+j) 0| * (2+2*((24+j:ℕ):ℚ)^2)

theorem slope_check :
    scan slopePoly24 (9900*tick) 15 3 = true ∧
    scan (mul (-1) slopePoly24) (-15300*tick) 15 3 = true ∧
    ((List.range 72).map price24).sum ≤ 26/1000 := by
  decide +kernel

end
end VortexM2.Ceiling
