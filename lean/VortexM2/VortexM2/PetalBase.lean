import VortexM2.PetalData

open Filter Set
namespace VortexM2.Petal
noncomputable section
open Sector
open Stem (coeff frequency unit)
open Wall (Poly)
open Bud (angle approx scalar scalar_ok)
open Frond (Pair Represents time)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Polynomial (eval derivative)

def entries (w : ℕ) := Graded.unpack 77 w
def poly (w : ℕ) (x : ℝ) := (terms 0 (entries w)).eval x / 2^120
def evaluated (w i : ℕ) (t : ℝ) := poly w (position i t)
def slope (w i : ℕ) (t : ℝ) :=
  (terms 0 (entries w)).derivative.eval (position i t)*(2/Sap.span i)/2^120

def code (w : ℕ) := Frond.cheb field 76 (entries w)
def rate (w i : ℕ) := (Frond.derivBlock field 76 (entries w)).scale (speed i)
def first (w : ℕ) := (Sap.ends (entries w)).1
def finish (w : ℕ) := (Sap.ends (entries w)).2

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
  exact (((terms 0 (entries w)).hasDerivAt (position i t)).comp t hd).div_const _

theorem code_ok (w : ℕ) : Exact field (code w) (fun x => 2^121*poly w x) := by
  apply (Frond.exact_cheb field (D:=76) (Frond.length 77 w)).congr
  intro x
  unfold poly entries
  ring

theorem rate_ok (w : ℕ) (hi : i < 10) :
    Exact field (rate w i) (fun x => 2^125*slope w i (Frond.time i x)) := by
  apply ((Frond.exact_deriv (k:=field) (D:=76) (by decide) (Frond.length 77 w)).scale
    (speed i)).congr
  intro x
  rw [slope,Stem.inverse,Frond.speed_eq hi]
  unfold entries
  ring


def table (m : ℕ) := if m = 2 then table2 else table3
def re (m i : ℕ) := (table m).getD (2*i) 0
def im (m i : ℕ) := (table m).getD (2*i+1) 0
def vector (m i : ℕ) (t : ℝ) : ℂ :=
  ⟨evaluated (re m i) i t,evaluated (im m i) i t⟩
def tangent (m i : ℕ) (t : ℝ) : ℂ :=
  ⟨slope (re m i) i t,slope (im m i) i t⟩

theorem vector_deriv (m i : ℕ) (t : ℝ) :
    HasDerivAt (vector m i) (tangent m i t) t := by
  have he := (derive (re m i) i t).ofReal_comp.add
    ((derive (im m i) i t).ofReal_comp.mul_const Complex.I)
  convert he using 1
  · funext x
    apply Complex.ext <;> simp [vector]
  · apply Complex.ext <;> simp [tangent]

end
end VortexM2.Petal
