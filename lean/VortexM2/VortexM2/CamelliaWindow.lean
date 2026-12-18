import VortexM2.CamelliaBranch
import VortexM2.CamelliaAccept
import VortexM2.RedwoodWindow

open Filter Set
namespace VortexM2.Camellia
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

theorem match_bound (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Catalpa.corrected m F y-table m 7 y| ≤ 98/10^15 := by
  have he := abs_le.mp (result hp hy)
  have ha := abs_le.mp (adj_error hp hy)
  have hc := abs_le.mp (compare (ready hp.order) hy)
  rw [Catalpa.corrected,abs_le]
  constructor <;> linarith only [he.1,he.2,ha.1,ha.2,hc.1,hc.2]

theorem track (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    let d := Limit.angle (place 7 y)
    Track (ray m F d) start (ceiling d) (table m 7 y) (79/10^14) := by
  dsimp only
  rw [← Cassis.phase_eq]
  exact Catalpa.full_track hp hy ((match_bound hp hy).trans (by norm_num))

theorem integral (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Graded.actual m F 7 y-table m 7 y| ≤ 91/10^14 :=
  Catalpa.integral hp hy ((match_bound hp hy).trans (by norm_num))

theorem window2 (hy : y ∈ Icc (-1:ℝ) 1) :
    |Graded.actual 2 initialNewtonProfile 7 y-table 2 7 y| ≤ 91/10^14 :=
  integral Aspen.two hy

theorem window3 (hy : y ∈ Icc (-1:ℝ) 1) :
    |Graded.actual 3 Solo.F 7 y-table 3 7 y| ≤ 91/10^14 :=
  integral Aspen.three hy

def Early (m : ℕ) (F : ℝ → ℝ) :=
  ∀ i < 7, ∀ x ∈ Icc (-1:ℝ) 1,
    let d := Limit.angle (place i x)
    Track (ray m F d) start (ceiling d) (table m i x) (79/10^14)

theorem rest (hp : Profile m F M) (hr : Early m F) : Elm.Early m F := by
  intro i hi x hx
  rcases lt_or_eq_of_le (show i ≤ 7 by omega) with h|h
  · exact hr i h x hx
  subst i
  exact track hp hx

theorem core (hp : Profile m F M) (hr : Early m F) : Lime.Core m F :=
  Redwood.core hp (rest hp hr)

end
end VortexM2.Camellia
