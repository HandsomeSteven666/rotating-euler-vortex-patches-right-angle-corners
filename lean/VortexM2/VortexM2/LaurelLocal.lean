import VortexM2.LaurelShift

open Filter Set
namespace VortexM2.Laurel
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

open Willow (Close same)
variable {O O₀ E S V₀ T₀ X₀ Y₀ D H J K : ℂ} {α β γ δ ε η ρ : ℝ}
variable {q w : State} {r₀ : Region}
def slope (m j : ℕ) (x y : ℝ) :=
  Maple.slope (Sepal.source m) (phase y*point j x)
def vector (m j : ℕ) (F : ℝ → ℝ) (x y : ℝ) :=
  Maple.vector m F (phase y*point j x)

theorem field_ok (hp : Profile m F M) (j : ℕ)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (hw : Near (ideal m (time (band j) x y)) w) :
    Bound (actual (point j x) (phase y/m) (slope m j x y) (vector m j F x y)) w := by
  have hc := bound hp (mem j hx hy) hw
  rw [oracle,Holly.angle,Holly.slope,← site_eq] at hc
  rw [actual,slope,vector,show (↑(phase y/m:ℝ):ℂ)*point j x = ↑(phase y*point j x/m:ℝ)
    by push_cast;ring]
  exact hc

def scale (j : ℕ) (x : ℝ) (D : ℂ) := if j = 7 then D/point j x else D
def diff (j : ℕ) (D J : ℂ) := if j = 7 then J-D else J

structure Success (r : Region) (w : State) (X Y O T D J H K : ℂ) : Prop where
  d : ‖D‖ ≤ r.size
  j : ‖J‖ ≤ r.rate
  h : ‖H‖ ≤ 6
  k : ‖K‖ ≤ 14
  f : ‖leading w X Y O T D J‖ ≤ r.tol
  g : ‖trailing w X Y T D H K‖ ≤ 1/2^62

theorem transfer (hp : Parameters q w r₀ X X₀ Y Y₀ O O₀ T T₀)
    (hx : ‖Z‖ ≤ r₀.step) (hc : Success r₀ w X₀ Y₀ O₀ T₀ D J H K) :
    ‖Z*leading q X Y O T D J‖ ≤ 1/2^59 ∧
    ‖-Z*remainder q X Y T T₀ D H K‖ ≤ 1/2^52 :=
  ⟨front hp hx hc.d hc.j hc.f,
    back hp (by rwa [norm_neg] : ‖-Z‖ ≤ r₀.step) hc.d hc.h hc.k hc.g⟩

end
end VortexM2.Laurel
