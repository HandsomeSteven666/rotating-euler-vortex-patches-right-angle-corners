import VortexM2.CalyxModels

open Filter Set
namespace VortexM2.Orchid
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Calyx (Chart bit row image entry rateC arg Align In)
open Frond (Pair)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def stride := 1856
def U0 : ℤ := 2^109
def B0 : ℤ := 24*U0
def common : ℤ := 55440
def denominator (m : ℕ) : ℤ := m*2^96*common*B0^12*U0^2

structure Bank where
  tab : ℕ
  re : ℕ
  im : ℕ
  freq : ℕ
  sine : ℕ
  modes : List ℕ
  err : ℕ

def column (w : ℕ) := Frond.cheb stride 76 (row w)
def product (u v : Pair) : Pair :=
  ⟨Block.plus stride (u.re.times v.re) ((u.im.times v.im).scale (-1)),
   Block.plus stride (u.re.times v.im) (u.im.times v.re)⟩

def axis (q : Bank) : Pair := ⟨column q.re,(column q.im).scale (-1)⟩
def mulPower (q : Bank) : ℕ → Pair
  | 0 => product (axis q) (axis q)
  | n+1 => product (mulPower q n) (axis q)

def coeffA (m n : ℕ) : ℤ :=
  m*2^96*9216*(common/((n+1:ℤ)*(n+2:ℤ)))*B0^(10-n)*U0
def coeffB (n : ℕ) : ℤ :=
  2^96*2304*(common/((n+1:ℤ)*(n+3:ℤ)))*B0^(9-n)

def term (m : ℕ) (q : Bank) (n : ℕ) :=
  let p := (mulPower q n).re
  let r := (mulPower q (n+1)).re
  let v := column (q.modes.getD n 0)
  (Block.plus stride (p.scale (coeffA m n)) ((r.times (column q.freq)).scale (coeffB n))).times v

def basic (m : ℕ) (q : Bank) :=
  let p := column q.im
  Block.plus stride ((column q.tab).scale (m*2^96*common*B0^12*U0))
    ((p.times p).scale (2*entry m*common*B0^12))

def zero (q : Bank) := ((mulPower q 0).re.times (column q.sine)).scale
  (1152*2^96*common*B0^10*U0)

def accum (m : ℕ) (q : Bank) : ℕ → Block
  | 0 => Block.plus stride (basic m q) (zero q)
  | n+1 => Block.plus stride (accum m q n) (term m q n)

def residual (m : ℕ) (q : Bank) :=
  Block.plus stride (accum m q 10) ((column q.err).scale (-(m*2^19*common*B0^12*U0^2)))

def verify (m : ℕ) (q : Bank) :=
  decide (10^13*Density.mass (row q.err) ≤ Calyx.limit m*2^76) &&
  Block.test stride 2129 (2^1622) (residual m q)

end
end VortexM2.Orchid
