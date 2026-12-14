import VortexM2.ContactEval

/-! The worked mixed cell C8.10. All polynomial and elementary bounds
below are replayed by the kernel from the two rational endpoints. -/
open Set
namespace VortexM2.Cell.Worked
open Eval Wall
noncomputable section

def x : ℚ := 2533338105905408/10^15
def y : ℚ := 2565487743376754/10^15
def a := (x:ℝ)
def c := (y:ℝ)

def la : RatInterval := ⟨98973793693/10^11,98973793694/10^11⟩
def ua : RatInterval := ⟨140757534227/10^11,140757534228/10^11⟩
def lc : RatInterval := ⟨99254878133/10^11,99254878134/10^11⟩
def uc : RatInterval := ⟨141314902131/10^11,141314902132/10^11⟩
def bl : RatInterval := ⟨87928459059/10^11,87928459062/10^11⟩
def bu : RatInterval := ⟨118580287632/10^11,118580287636/10^11⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem domain : a ∈ Icc (1/1000) Real.pi ∧ c ∈ Icc (1/1000) Real.pi ∧
    a < c ∧ 7*c ≤ 10*a := by
  norm_num [a,c,x,y]
  all_goals constructor <;> linarith [Real.pi_gt_three]

private theorem za : checkZ x 963199205588 = true := by decide +kernel
private theorem zc : checkZ y 966924775891 = true := by decide +kernel

theorem wallsA : la.Encloses (bot 8 a) ∧ ua.Encloses (top 8 a) := by
  have h := atWalls (l := 654758445585) (i := 930857235671) domain.1 za
    (by decide +kernel) (by decide +kernel)
  exact ⟨Eval.cast h.1 (by decide +kernel),Eval.cast h.2 (by decide +kernel)⟩

theorem wallsC : lc.Encloses (bot 8 c) ∧ uc.Encloses (top 8 c) := by
  have h := atWalls (l := 653996207652) (i := 930812828901) domain.2.1 zc
    (by decide +kernel) (by decide +kernel)
  exact ⟨Eval.cast h.1 (by decide +kernel),Eval.cast h.2 (by decide +kernel)⟩

theorem parameters :
    bl.Encloses (beta 8 (bot 8 c) (bot 8 a)) ∧ bu.Encloses (beta 8 (top 8 a) (top 8 c)) :=
  ⟨atB wallsC.1 wallsA.1 (by decide +kernel),atB wallsA.2 wallsC.2 (by decide +kernel)⟩

#print axioms parameters
end
end VortexM2.Cell.Worked
