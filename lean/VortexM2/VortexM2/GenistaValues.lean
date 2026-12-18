import VortexM2.GenistaCodes

open Filter Set
namespace VortexM2.Genista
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

open Frond (Pair Represents)
open Petal (sub bounded mul sub_ok mul_ok)
open Cassis (Vector)
open Wisteria (Band scaled mix orient moments)
open Laburnum (liftP rateP atX rate)
open Sorbus (time)
variable {q q₁ q₂ : Pair} {f g : ℝ → ℂ} {w v : Vector}


def rawP (m i : ℕ) (x : ℝ) : ℕ → ℂ
  | 0 => orient m (liftP (Laburnum.tableAt m i 0) x)
  | n+1 => liftP (entry m i n) x

def rawD (m i : ℕ) (x : ℝ) : ℕ → ℂ
  | 0 => orient m (rateP (Laburnum.tableAt m i 0) i x)
  | n+1 => rateP (entry m i n) i x

def rawB (m i : ℕ) (x : ℝ) (n : ℕ) := (1-(n:ℂ))*rawP m i x n-rawD m i x n
def valueB (m i : ℕ) (x : ℝ) (n : ℕ) := (2:ℂ)^n*rawB m i x n
def valueP (m i : ℕ) (x : ℝ) (n : ℕ) := (2:ℂ)^n*rawP m i x n
def valueD (m i : ℕ) (x : ℝ) (n : ℕ) := (2:ℂ)^n*rawD m i x n

theorem raw_zero (m i : ℕ) (x : ℝ) :
    rawB m i x 0 = orient m (Laburnum.valueB m i x 0) := by
  simp only [rawB,rawP,rawD,orient,Laburnum.valueB]
  split <;> ring

theorem zero (m i : ℕ) (x : ℝ) :
    valueB m i x 0 = orient m (Laburnum.valueB m i x 0) := by
  rw [valueB,pow_zero,one_mul,raw_zero]

theorem line_ok (w n : ℕ) (hi : i < 7) :
    Exact field (line w i n) (fun x => 2^105*((1-(n:ℝ))*atX w x-rate w i x)) := by
  apply (((Petal.code_ok w).scale (16*(1-(n:ℤ)))).plus
    ((Petal.rate_ok w (show i < 10 by omega)).scale (-1))).congr
  intro x
  rw [Petal.slope,Stem.inverse]
  unfold Laburnum.atX Laburnum.rate Petal.poly
  push_cast
  ring

theorem code_ok (m n : ℕ) (hi : i < 7) :
    Represents (code m i n) (2^105) (fun x => rawB m i x n) := by
  cases n with
  | zero =>
    simp only [code,raw_zero,orient]
    have hh := Laburnum.b_ok m (i:=i) (by omega) 0
    split
    · exact hh
    simpa only [Int.cast_neg,Int.cast_one,neg_one_mul] using Ilex.int_ok hh (-1)
  | succ n =>
    constructor
    · apply (line_ok _ (n+1) hi).congr
      intro x
      simp [rawB,rawP,rawD,Complex.mul_re,Laburnum.liftP,Laburnum.rateP]
    apply (line_ok _ (n+1) hi).congr
    intro x
    simp [rawB,rawP,rawD,Complex.mul_im,Laburnum.liftP,Laburnum.rateP]

end
end VortexM2.Genista
