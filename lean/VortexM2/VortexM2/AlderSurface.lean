import VortexM2.FirJoin

open Set hiding prod
namespace VortexM2.Alder
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load Exact shape sheet select)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y t a₀ b₀ h l ε δ : ℝ} {v₀ : Grid} {Z W X Y : ℂ}

open Polynomial (C derivative)

def τ (i : ℕ) := Polynomial.Chebyshev.T ℝ (i:ℤ)

def upright : ℕ → Grid → ℝ → Polynomial ℝ
  | _, [], _ => 0
  | i, p::q, x => C ((terms 0 p).eval x)*τ i + upright (i+1) q x

def value (i : ℕ) (v : Grid) (x y : ℝ) := (sheet i v y).eval x
def dx (i : ℕ) (v : Grid) (x y : ℝ) := (sheet i v y).derivative.eval x
def dy (i : ℕ) (v : Grid) (x y : ℝ) := (upright i v x).derivative.eval y

theorem agree (i : ℕ) (v : Grid) (x y : ℝ) :
    (upright i v x).eval y = value i v x y := by
  unfold value
  induction v generalizing i with
  | nil => simp [upright,sheet]
  | cons p v ih =>
    simp only [upright,sheet,τ,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,ih,
      ← chebEval_eq_poly]
    ring

theorem sum (i : ℕ) (p : Poly) (v : Grid) (x y : ℝ) :
    value i (p::v) x y = (terms 0 p).eval x*(τ i).eval y+value (i+1) v x y := by
  rw [← agree,← agree,upright,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]

theorem sum_x (i : ℕ) (p : Poly) (v : Grid) (x y : ℝ) :
    dx i (p::v) x y = (terms 0 p).derivative.eval x*(τ i).eval y+dx (i+1) v x y := by
  rw [dx,dx,sheet,Polynomial.derivative_add,Polynomial.derivative_C_mul,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,chebEval_eq_poly,mul_comm]
  rfl

theorem sum_y (i : ℕ) (p : Poly) (v : Grid) (x y : ℝ) :
    dy i (p::v) x y = (terms 0 p).eval x*(τ i).derivative.eval y+dy (i+1) v x y := by
  rw [dy,dy,upright,Polynomial.derivative_add,Polynomial.derivative_C_mul,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C]

theorem path {X Y : ℝ → ℝ} (hX : HasDerivAt X h t) (hY : HasDerivAt Y l t)
    (i : ℕ) (v : Grid) :
    HasDerivAt (fun s => value i v (X s) (Y s))
      (h*dx i v (X t) (Y t)+l*dy i v (X t) (Y t)) t := by
  induction v generalizing i with
  | nil => simp only [value,dx,dy,upright,sheet,Polynomial.derivative_zero,Polynomial.eval_zero,
      mul_zero,add_zero];exact hasDerivAt_const _ _
  | cons p v ih =>
    simp only [sum,sum_x,sum_y]
    have hx := ((terms 0 p).hasDerivAt (X t)).comp t hX
    have hy := ((τ i).hasDerivAt (Y t)).comp t hY
    convert (hx.mul hy).add (ih (i+1)) using 1
    simp only [Function.comp_apply]
    ring

end
end VortexM2.Alder
