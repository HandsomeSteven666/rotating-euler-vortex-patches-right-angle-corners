import VortexM2.WillowDistance

open Filter Set
namespace VortexM2.Willow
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

open Cedar (Grid)
open Alder (value Input)

def edge (b : Bool) (v : Grid) : Poly :=
  v.map (fun p => if b then (Sap.ends p).2 else (Sap.ends p).1)

theorem edge_eq (b : Bool) (v : Grid) (i : ℕ) (y : ℝ) :
    (terms i (edge b v)).eval y = value i v (if b then 1 else -1) y := by
  induction v generalizing i with
  | nil => simp [value,Cedar.sheet,terms,edge]
  | cons p v ih =>
    rw [Alder.sum,show edge b (p::v) =
      (if b then (Sap.ends p).2 else (Sap.ends p).1)::edge b v by rfl,terms,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,ih]
    cases b <;> simp [Alder.τ,Sap.ends_left,Sap.ends_right]

def boundary (k w : ℕ) (p : Input) :=
  Cedar.vertical (Frond.cheb (k*w) 36 (edge false p.data))

theorem boundary_ok (k w : ℕ) {p : Input} (ht : p.rows.length ≤ 37) :
    Cedar.Exact k w (boundary k w p) (fun _ y => 2^111*p.atPoint (-1) y) := by
  have hh : (edge false p.data).length ≤ 36+1 := by simpa [edge,Input.data] using ht
  apply (Cedar.along_y k w hh).congr
  intro x y
  rw [edge_eq,Input.atPoint,if_neg (by decide)]
  ring

def phase (y : ℝ) := Limit.angle (1+Alder.outer y)
def step (x : ℝ) := Real.exp (Alder.inner x)
def shiftAt (m : ℕ) (p : Bool) (y : ℝ) := -Maple.pick p (Alder.vector m (-1) y)

theorem base (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖Maple.vector m F (phase y)-Alder.vector m (-1) y‖ ≤ 1/2^76 := by
  have hh := Alder.vector_error hp.near (by norm_num : (-1:ℝ) ∈ Icc (-1:ℝ) 1) hy
  simpa [Alder.site,Alder.inner,phase] using hh

theorem shift_close (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    ‖shift m F (phase y) p-shiftAt m p y‖ ≤ 1/2^76 := by
  rw [shift,shiftAt,← neg_sub',norm_neg,Maple.pick_sub,Maple.pick_norm]
  exact base hp hy

end
end VortexM2.Willow
