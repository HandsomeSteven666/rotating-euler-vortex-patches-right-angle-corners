import VortexM2.AzaleaSlice

open Filter Set
namespace VortexM2.Azalea
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Acacia (atY row)
open Sorbus (site)
open Prunus (tableAt atX)
open Willow (Close)

def amount (m n : ℕ) (y : ℝ) :=
  96*atX (source m n) (abscissa y)-start*atX (source m n) 1
def term (m n : ℕ) (y : ℝ) := 96*atY (column m n) y

theorem term_ok (hm : m ∈ Icc 2 3) (hy : y ∈ Icc (-1:ℝ) 1) (hn : n ≤ 5) :
    Close (↑(amount m n y):ℂ) (↑(term m n y):ℂ) 200 (1/2^50) := by
  have hc := valid hm hn
  have he := abs_le.mp (close hc hy)
  have ht := abs_le.mp (bound hc (show 1 ∈ Icc (-1:ℝ) 1 by norm_num))
  have hh := abs_le.mp (bound hc (aligned hy).1)
  refine Willow.close (α:=193) ?_ ?_ (by norm_num)
  · rw [amount,Complex.norm_real,Real.norm_eq_abs,abs_le,start]
    constructor <;> linarith only [hh.1,hh.2,ht.1,ht.2]
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,amount,term,abs_le,start]
  constructor <;> linarith only [he.1,he.2,ht.1,ht.2]

def spin (m : ℕ) := if m = 2 then spin2 else spin3
def v (m : ℕ) (F : ℝ → ℝ) (y : ℝ) := -Maple.vector m F (site y)
def g (m : ℕ) (F : ℝ → ℝ) (y : ℝ) := (↑(site y/m:ℝ):ℂ)*v m F y

def ecode (m : ℕ) := Frond.cheb field 49 (Tamarix.row (Tamarix.column m).e)
def ePair (m : ℕ) : Frond.Pair := ⟨ecode m,Bud.scalar 0⟩
def gap (m : ℕ) := Petal.sub ((ePair m).times (Aralia.turn m true))
    (Petal.mul (Aralia.pair (spin m)) (2^111))

theorem e_ok (m : ℕ) : Frond.Represents (ePair m) (2^111)
    (fun y => (Tamarix.theta m y:ℂ)) := by
  constructor
  · apply (Frond.exact_cheb field (D:=49) (Frond.length 50 (Tamarix.column m).e)).congr
    intro y
    rw [Complex.ofReal_re,Tamarix.theta,Tamarix.atY,Tamarix.row,Calyx.value]
    ring
  apply (Bud.scalar_ok _ _).congr
  intro y
  simp

theorem spin_gap (hm : m ∈ Icc 2 3) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖(Tamarix.theta m y:ℂ)*Acacia.turn m true y-(spin m).val y‖ ≤ 1/2^81 := by
  have hc : Petal.bounded (gap m) 243 (2^124) = true := by
    obtain ⟨_,_⟩ := hm
    interval_cases m <;> decide +kernel
  have hh := (e_ok m).times (Aralia.turn_ok m true)
  have ha := Petal.mul_ok (Aralia.pair_ok (spin m)) (2^111)
  rw [Int.cast_pow,Int.cast_ofNat] at ha
  have he := Petal.packed (Petal.sub_ok hh ha) (by positivity) hc hy
  push_cast at he
  linarith only [he]

theorem spin_ok (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Close (g m F y) ((spin m).val y) (1/4) (1/2^78) := by
  have hv : Close (v m F y) (Acacia.turn m true y) 2 (1/2^74) := Acacia.direction hp hy true
  have ht : Close (↑(site y/m:ℝ)) (↑(Tamarix.theta m y)) (1/4000) (1/2^83) := by
    have h := (Sorbus.window hy).ratio hp.order.1
    refine Willow.close (α:=1/5000) ?_ ?_ (by norm_num)
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.1]
      exact h.2
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact Aralia.precise hp hy
  have he := ht.mul hv
  refine Willow.close he.exact ?_ (by norm_num)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add he.gap (spin_gap hp.order hy)).trans (by norm_num))

end
end VortexM2.Azalea
