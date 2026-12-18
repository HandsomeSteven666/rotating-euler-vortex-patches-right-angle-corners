import VortexM2.CassisModels

open Filter Set
namespace VortexM2.Linden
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

open Cassis (Input Pair Panel panel)
open Density (mass)
open Alder (value)
open Cedar (Grid)
variable {w l : ℕ} {p : Input} {q : Pair} {a₀ b₀ : ℤ}


def count : ℕ → ℕ → List ℕ → Grid
  | _,0,_ => []
  | _,_,[] => []
  | n,z,w::ws => Graded.unpack (min (z%64) n) w :: count n (z/64) ws

def loss : ℕ → Grid → ℤ
  | _, [] => 0
  | z, r::v => mass (r.drop (z%64)) + loss (z/64) v

def rows (p : Input) (z : ℕ) := count (p.degree+1) z p.rows
def test (p : Input) (z : ℕ) := decide (loss z p.data ≤ 2^30)

theorem unpack (n k w : ℕ) :
    Graded.unpack (min k n) w = (Graded.unpack n w).take k := by
  induction n generalizing k w with
  | zero => simp [Graded.unpack]
  | succ n ih =>
    cases k with
    | zero => simp [Graded.unpack]
    | succ k =>
      rw [show min (k+1) (n+1) = min k n + 1 by omega,Graded.unpack,Graded.unpack]
      split
      · simp
      simp only [List.take_succ_cons,ih]

theorem clipped (n z w : ℕ) (v : List ℕ) (i : ℕ) :
    value i (count n z (w::v)) x y =
    (terms 0 ((Graded.unpack n w).take (z%64))).eval x*chebEval i y+
    value (i+1) (count n (z/64) v) x y := by
  cases z with
  | zero => simp [count,value,Cedar.sheet,terms]
  | succ z =>
    rw [count,Alder.sum,unpack,Alder.τ,← chebEval_eq_poly]
    omega

theorem line (p : Poly) (i k : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) :
    |(terms i p).eval x-(terms i (p.take k)).eval x| ≤ (mass (p.drop k):ℝ) := by
  induction p generalizing i k with
  | nil => simp [mass,terms]
  | cons a p ih =>
    cases k with
    | zero => simpa [terms] using Hemlock.sum_bound hx (a::p) i
    | succ k =>
      rw [List.take_succ_cons,List.drop_succ_cons,terms,terms,Polynomial.eval_add,
        Polynomial.eval_add,add_sub_add_left_eq_sub]
      exact ih _ _

theorem crop (n z : ℕ) (v : List ℕ) (i : ℕ)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    let g := v.map (Graded.unpack n)
    |value i g x y-value i (count n z v) x y| ≤ (loss z g:ℝ) := by
  induction v generalizing i z with
  | nil => cases z <;> simp [loss,count,value,Cedar.sheet]
  | cons w v ih =>
    dsimp only [List.map_cons]
    rw [Alder.sum,Alder.τ,← chebEval_eq_poly,clipped,add_sub_add_comm,← sub_mul,loss,Int.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih _ _))
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (chebEval_abs_le_one i hy.1 hy.2)).trans
      (line _ _ _ hx)

end
end VortexM2.Linden
