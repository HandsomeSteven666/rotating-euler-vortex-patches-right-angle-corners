import VortexM2.MapleCertify

open Filter Set
namespace VortexM2.Birch
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Stem (code rate poly evaluated coeff frequency unit)
open Bud (scalar scalar_ok)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Polynomial (derivative)

def kernel (P : ℝ → ℝ) (x : ℝ) := 1-(x+x^2)*P x-x^3*deriv P x

theorem slope_eq (P : ℝ → ℝ) (s : ℝ) :
    Maple.slope P s = (1-s/Real.pi)*kernel P (centerZ s) := by
  rw [Maple.slope,mellinQ,kernel]
  ring

theorem source_derivative (a : Poly) (x : ℝ) :
    2*(derivative (terms 0 a)).eval (2*x-1) = (10:ℝ)^31*deriv (Hol.source a) x := by
  have hd : HasDerivAt (fun y => 2*y-1) 2 x := by
    simpa using (((hasDerivAt_id' x).const_mul 2).sub_const 1)
  have he : Hol.source a = fun y => (terms 0 a).eval (2*y-1)/10^31 := by
    funext y
    rw [Bud.source_eq]
    ring
  have hh := ((((terms 0 a).hasDerivAt (2*x-1)).comp x hd).div_const ((10:ℝ)^31)).deriv
  simp only [Function.comp_apply] at hh
  rw [he,hh]
  ring

def variableBlock := Block.plus field (scalar 2) (Bud.power 0)
def formula (a : Poly) :=
  let z := variableBlock
  let y := z.times z
  let v := Frond.cheb field 127 a
  let w := Frond.derivBlock field 127 a
  Block.plus field (scalar (128*10^31))
    (Block.plus field ((Block.plus field (z.scale (-16)) (y.scale (-4))).times v)
      (((y.times z).times w).scale (-4)))

theorem variable_ok : Exact field variableBlock (fun x => 2*x+2) := by
  apply ((scalar_ok field 2).plus (Bud.power_ok 0)).congr
  intro x
  norm_num [Bud.basis,chebEval]
  ring

theorem formula_ok (ha : A.length ≤ 128) :
    Exact field (formula A)
      (fun y => 128*10^31*kernel (Hol.source A) ((y+1)/2)) := by
  have hy := variable_ok.times variable_ok
  have hv := Frond.exact_cheb field (D:=127) ha
  have hw := Frond.exact_deriv (by decide : 0 < field) (D:=127) ha
  apply ((scalar_ok field (128*10^31)).plus
    ((((variable_ok.scale (-16)).plus (hy.scale (-4))).times hv).plus
      (((hy.times variable_ok).times hw).scale (-4)))).congr
  intro y
  have ht := Bud.source_eq A ((y+1)/2)
  have hu := source_derivative A ((y+1)/2)
  rw [show 2*((y+1)/2)-1 = y by ring] at ht hu
  rw [ht,show (derivative (terms 0 A)).eval y =
    (10:ℝ)^31*deriv (Hol.source A) ((y+1)/2)/2 by linarith only [hu],kernel]
  push_cast
  ring

end
end VortexM2.Birch
