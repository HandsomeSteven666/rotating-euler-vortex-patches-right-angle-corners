import VortexM2.StemAngles
import VortexM2.RatPiPrecise

open Filter Set
namespace VortexM2.Stem
noncomputable section
open Sector
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Polynomial (eval derivative)

def unit : ℤ := 2^120
def piCode : ℤ := 4175892906503776358826876457663557747
def sineCode : ℤ := 1151145211771211880406591623772527646

def coeff (i : ℕ) := angles.getD i 0
def poly (w : ℕ) (x : ℝ) := (terms 0 (lift w)).eval x / 2^120
def evaluated (w i : ℕ) (t : ℝ) := poly w (position i t)
def slope (w i : ℕ) (t : ℝ) :=
  (terms 0 (lift w)).derivative.eval (position i t)*(2/Sap.span i)/2^120

def code (w : ℕ) := Frond.component w
def rate (w i : ℕ) := (Frond.derivBlock field 64 (lift w)).scale (speed i)
def first (w : ℕ) := (Sap.ends (lift w)).1
def finish (w : ℕ) := (Sap.ends (lift w)).2

theorem left (w i : ℕ) : evaluated w i (knot i) = (first w:ℝ)/2^120 := by
  simp only [evaluated,poly,position,sub_self,mul_zero,zero_sub,Sap.ends_left,
    Nat.cast_zero,Polynomial.Chebyshev.T_zero,Polynomial.eval_one,one_mul,first]

theorem right (w i : ℕ) : evaluated w i (knot (i+1)) = (finish w:ℝ)/2^120 := by
  have he : position i (knot (i+1)) = 1 := by
    change 2/Sap.span i*Sap.span i-1 = 1
    rw [div_mul_cancel₀ _ (Sap.positive i).ne']
    norm_num
  rw [evaluated,poly,he,Sap.ends_right,finish]

theorem derive (w i : ℕ) (t : ℝ) :
    HasDerivAt (evaluated w i) (slope w i t) t := by
  have hd : HasDerivAt (position i) (2/Sap.span i) t := by
    simpa only [mul_one] using ((((hasDerivAt_id' t).sub_const (knot i)).const_mul
      (2/Sap.span i)).sub_const 1)
  exact (((terms 0 (lift w)).hasDerivAt (position i t)).comp t hd).div_const _

theorem code_ok (w : ℕ) : Exact field (code w) (fun x => 2^121*poly w x) := by
  apply (Frond.exact_cheb field (D:=64) (Frond.length 65 w)).congr
  intro x
  unfold poly lift
  ring

theorem inverse (i : ℕ) (x : ℝ) : position i (Frond.time i x) = x := by
  have hh := Sap.positive i
  rw [position,Frond.time,add_sub_cancel_left]
  field_simp
  ring

theorem rate_ok (w : ℕ) (hi : i < 10) :
    Exact field (rate w i) (fun x => 2^125*slope w i (Frond.time i x)) := by
  apply ((Frond.exact_deriv (k:=field) (D:=64) (by decide) (Frond.length 65 w)).scale
    (speed i)).congr
  intro x
  rw [slope,inverse,Frond.speed_eq hi]
  unfold lift
  ring

theorem link_pi : |(piCode:ℝ)/2^120-Real.pi| ≤ 1/2^120 := by
  rw [abs_le,piCode]
  push_cast
  constructor <;> linarith only [RatInterval.piPrecise_lower,RatInterval.piPrecise_upper]

end
end VortexM2.Stem
