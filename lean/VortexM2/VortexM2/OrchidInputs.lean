import VortexM2.OrchidEngine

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

structure Tile where
  chart : Chart
  a : ℤ
  b : ℤ

def sample (q : Tile) (p : Poly) (e w : ℕ) :=
  decide (Density.mass p ≤ 32*2^e) && Calyx.check q.a q.b p e w

def tableTest (m i : ℕ) (q : Tile) (r : Bank) :=
  decide (Density.mass (codes m i) ≤ 32*2^84) &&
    Calyx.check q.chart.a q.chart.b (codes m i) 84 r.tab

def reTest (m j : ℕ) (q : Tile) (r : Bank) :=
  Calyx.check q.chart.c q.chart.d (Petal.entries (Petal.re m j)) 120 r.re

def imTest (m j : ℕ) (q : Tile) (r : Bank) :=
  Calyx.check q.chart.c q.chart.d (Petal.entries (Petal.im m j)) 120 r.im

def freqTest (k : ℕ) (q : Tile) (r : Bank) := sample q (lift (coeff k)) 120 r.freq

def sinTest (m k : ℕ) (q : Tile) (r : Bank) :=
  if m = 2 then sample q (lift (Stem.im 2 0 k)) 120 r.sine else decide (r.sine = 0)

def modeTest (m k : ℕ) (q : Tile) (r : Bank) (n : ℕ) :=
  sample q (Sap.coeffs m n k) (101-3*n) (r.modes.getD n 0)

structure Valid (m i j k : ℕ) (q : Tile) (r : Bank) : Prop where
  tab : tableTest m i q r = true
  re : reTest m j q r = true
  im : imTest m j q r = true
  freq : freqTest k q r = true
  sine : sinTest m k q r = true
  mode : ∀ n < 10, modeTest m k q r n = true
  packed : verify m r = true

end
end VortexM2.Orchid
