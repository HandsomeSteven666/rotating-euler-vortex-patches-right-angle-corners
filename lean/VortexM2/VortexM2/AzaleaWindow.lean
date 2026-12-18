import VortexM2.AzaleaCompare
import VortexM2.CamelliaWindow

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

theorem match_bound (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Acacia.result m F y+Sorbus.correction m F y-table m 6 y| ≤ 18/10^14 := by
  have he := abs_le.mp (Aralia.result hp hy)
  have ha := abs_le.mp (adj_error hp hy)
  have hc := abs_le.mp (compare (accepted hp.order) hy)
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,ha.1,ha.2,hc.1,hc.2]

theorem track (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    let d := Limit.angle (place 6 y)
    Track (ray m F d) start (ceiling d) (table m 6 y) (79/10^14) :=
  Sorbus.complete hp hy (Acacia.track hp hy) (match_bound hp hy)

theorem integral (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Graded.actual m F 6 y-table m 6 y| ≤ 91/10^14 := by
  have hd := (Sorbus.window hy).full.phase
  have he := track hp hy
  have ht := Track.join Lime.begins (Lime.before hd) (Lime.first_interval hp hd) he
  rw [zero_add] at ht
  have hh := ht.sound (Clover.integrable hp.order.1 hp.graph.frame hd)
  have hl := Clover.strip_error hp.order hp.graph.frame hd
  rw [Clover.strip] at hl
  rw [Graded.actual]
  exact (abs_sub_le _ _ _).trans ((add_le_add hl hh).trans (by norm_num))

theorem window2 (hy : y ∈ Icc (-1:ℝ) 1) :
    |Graded.actual 2 initialNewtonProfile 6 y-table 2 6 y| ≤ 91/10^14 :=
  integral Aspen.two hy

theorem window3 (hy : y ∈ Icc (-1:ℝ) 1) :
    |Graded.actual 3 Solo.F 6 y-table 3 6 y| ≤ 91/10^14 :=
  integral Aspen.three hy

def Early (m : ℕ) (F : ℝ → ℝ) :=
  ∀ i < 6, ∀ x ∈ Icc (-1:ℝ) 1,
    let d := Limit.angle (place i x)
    Track (ray m F d) start (ceiling d) (table m i x) (79/10^14)

theorem rest (hp : Profile m F M) (hr : Early m F) : Camellia.Early m F := by
  intro i hi x hx
  rcases lt_or_eq_of_le (show i ≤ 6 by omega) with h|h
  · exact hr i h x hx
  subst i
  exact track hp hx

theorem core (hp : Profile m F M) (hr : Early m F) : Lime.Core m F :=
  Camellia.core hp (rest hp hr)

end
end VortexM2.Azalea
