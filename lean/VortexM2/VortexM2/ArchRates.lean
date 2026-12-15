import VortexM2.ArchPrimitive

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

def prim0 (x : ℝ) := (0/1000) + (1460/1000)*x^1 + (-625/1000)*x^2
def ded0 (x : ℝ) := (0/4000) + (7300/4000)*x^1 + (-5625/4000)*x^2
def der0 (x : ℝ) := (7300/4000) + (-11250/4000)*x^1

theorem pair0 : Pair prim0 ded0 := by
  intro x
  unfold prim0 ded0
  refine ⟨_,(((hasDerivAt_const x (0/1000:ℝ)).add ((hasDerivAt_pow 1 x).const_mul (1460/1000:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-625/1000:ℝ))),?_⟩
  norm_num
  ring

theorem slope0 (x : ℝ) : HasDerivAt ded0 (der0 x) x := by
  unfold ded0 der0
  convert (((hasDerivAt_const x (0/4000:ℝ)).add ((hasDerivAt_pow 1 x).const_mul (7300/4000:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-5625/4000:ℝ))) using 1
  norm_num
  ring

def check0Data : Wall.Poly := [14,-81,79,79,225]

theorem check0 (hx : x ∈ Icc 0 1) :
    der0 x*(1+x)*(1+x^2) ≤ 2*(1-x) := by
  have h : Wall.scan check0Data 0 16 16 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num at hx ⊢; exact hx)
  rw [Int.cast_zero] at hh
  have he : Wall.val check0Data x = 80 * ((2*(1-x)) - (der0 x*(1+x)*(1+x^2))) := by
    norm_num [check0Data,Wall.val,der0]
    ring
  linarith only [he,hh]

def prim1 (x : ℝ) := (0/10000) + (31992/10000)*x^1 + (-51570/10000)*x^2 + (40869/10000)*x^3 + (-13142/10000)*x^4
def ded1 (x : ℝ) := (0/40000) + (159960/40000)*x^1 + (-464130/40000)*x^2 + (531297/40000)*x^3 + (-223414/40000)*x^4
def der1 (x : ℝ) := (159960/40000) + (-928260/40000)*x^1 + (1593891/40000)*x^2 + (-893656/40000)*x^3

theorem pair1 : Pair prim1 ded1 := by
  intro x
  unfold prim1 ded1
  refine ⟨_,(((((hasDerivAt_const x (0/10000:ℝ)).add ((hasDerivAt_pow 1 x).const_mul (31992/10000:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-51570/10000:ℝ))).add ((hasDerivAt_pow 3 x).const_mul (40869/10000:ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-13142/10000:ℝ))),?_⟩
  norm_num
  ring

theorem slope1 (x : ℝ) : HasDerivAt ded1 (der1 x) x := by
  unfold ded1 der1
  convert (((((hasDerivAt_const x (0/40000:ℝ)).add ((hasDerivAt_pow 1 x).const_mul (159960/40000:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-464130/40000:ℝ))).add ((hasDerivAt_pow 3 x).const_mul (531297/40000:ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-223414/40000:ℝ))) using 1
  norm_num
  ring

def check1Data : Wall.Poly := [4000,9714000,-107943540,312976660,95214491,-920009374,142938119,660411784]

theorem check1 (hx : x ∈ Icc 0 1) :
    der1 x*(1+x)^2*(1+739/100*x^2) ≤ 4+2*x-2*(739/100)*x := by
  have h : Wall.scan check1Data 0 59 59 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num at hx ⊢; exact hx)
  rw [Int.cast_zero] at hh
  have he : Wall.val check1Data x = 4000000 * ((4+2*x-2*(739/100)*x) - (der1 x*(1+x)^2*(1+739/100*x^2))) := by
    norm_num [check1Data,Wall.val,der1]
    ring
  linarith only [he,hh]

def prim2 (x : ℝ) := (-5/1000) + (5378/1000)*x^1 + (-7895/1000)*x^2 + (5849/1000)*x^3 + (-1782/1000)*x^4
def ded2 (x : ℝ) := (-5/4000) + (26890/4000)*x^1 + (-71055/4000)*x^2 + (76037/4000)*x^3 + (-30294/4000)*x^4

theorem pair2 : Pair prim2 ded2 := by
  intro x
  unfold prim2 ded2
  refine ⟨_,(((((hasDerivAt_const x (-5/1000:ℝ)).add ((hasDerivAt_pow 1 x).const_mul (5378/1000:ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-7895/1000:ℝ))).add ((hasDerivAt_pow 3 x).const_mul (5849/1000:ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-1782/1000:ℝ))),?_⟩
  norm_num
  ring

def check2Data : Wall.Poly := [5,2725,-23200,56463,-11542,-66174,14845,30294]

theorem check2 (hx : x ∈ Icc 0 1) :
    ded2 x*(1+x)^3 ≤ 2*x*(1+x)+54/10*x*(1-x) := by
  have h : Wall.scan check2Data 0 20 20 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num at hx ⊢; exact hx)
  rw [Int.cast_zero] at hh
  have he : Wall.val check2Data x = 4000 * ((2*x*(1+x)+54/10*x*(1-x)) - (ded2 x*(1+x)^3)) := by
    norm_num [check2Data,Wall.val,ded2]
    ring
  linarith only [he,hh]

end
end VortexM2.Arch
