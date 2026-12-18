import VortexM2.OrchidTerms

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

def head (m : ℕ) (q : Bank) (x : ℝ) :=
  image q.tab x+Pollen.gain (rotation q x) (BoundaryLog.target m (entry m))

def initial (m : ℕ) (q : Bank) (x : ℝ) :=
  Pollen.start m (rotation q x) (-2*image q.sine x)

def result (m : ℕ) (q : Bank) (x : ℝ) :=
  head m q x + Pollen.sum m (rotation q x) (BoundaryLog.width m (image q.freq x))
    (-2*image q.sine x) (modes q x)

theorem basic_ok (hm : m ∈ Icc 2 3) (q : Bank) :
    Exact stride (basic m q) (fun x => (denominator m:ℝ)*head m q x) := by
  have hn : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by have := hm.1;omega)
  apply (((column_ok _).scale _).plus (((column_ok _).times (column_ok _)).scale _)).congr
  intro x
  rw [head,rotation,Pollen.gain,BoundaryLog.target,Tail.rate,denominator]
  push_cast
  field_simp
  ring

theorem zero_ok (hm : m ∈ Icc 2 3) (q : Bank) :
    Exact stride (zero q) (fun x => (denominator m:ℝ)*initial m q x) := by
  have hn : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by have := hm.1;omega)
  apply (((real_power q 0).times (column_ok _)).scale _).congr
  intro x
  rw [initial,Pollen.start,denominator]
  push_cast
  field_simp
  ring

theorem accum_ok (hm : m ∈ Icc 2 3) (q : Bank) (hn : n ≤ 10) :
    Exact stride (accum m q n) (fun x => (denominator m:ℝ)*(head m q x+
      (initial m q x+∑ j ∈ Finset.range n, weight m q x j*modes q x j))) := by
  induction n with
  | zero =>
    rw [accum]
    apply ((basic_ok hm q).plus (zero_ok hm q)).congr
    intro x
    rw [Finset.range_zero,Finset.sum_empty,add_zero,mul_add]
  | succ n ih =>
    rw [accum]
    apply ((ih (by omega)).plus (term_ok hm q hn)).congr
    intro x
    rw [Finset.sum_range_succ]
    ring

theorem result_ok (hm : m ∈ Icc 2 3) (q : Bank) :
    Exact stride (accum m q 10) (fun x => (denominator m:ℝ)*result m q x) :=
  accum_ok hm q le_rfl

theorem residual_ok (hm : m ∈ Icc 2 3) (q : Bank) :
    Exact stride (residual m q) (fun x => (denominator m:ℝ)*(result m q x-
      Calyx.value (row q.err) 76 x)) := by
  apply ((result_ok hm q).plus ((column_ok q.err).scale _)).congr
  intro x
  rw [Calyx.value,Calyx.image,denominator,U0]
  push_cast
  ring

end
end VortexM2.Orchid
