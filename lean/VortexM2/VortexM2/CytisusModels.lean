import VortexM2.CytisusData2
import VortexM2.CytisusData3
import VortexM2.AraliaModels

open Filter Set
namespace VortexM2.Cytisus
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

open Aralia (valid sound first first_ok view)
open Frond (Pair Represents)
open Petal (sub mul bounded sub_ok mul_ok)
open Bud (scalar scalar_ok)
open Ilex (add add_ok int_ok repack number number_ok Step residual tail series extend)
variable {q₁ q₂ : Pair} {f g : ℝ → ℂ}

open Ilex (origin origin_ok target target_ok baseAt baseCode baseCode_ok approx)
def ctr (m : ℕ) := if m = 2 then b2 else b3
def join (m : ℕ) (p : Bool) :=
  if m = 2 then (if p then s12 else s02) else (if p then s13 else s03)
def endp (m : ℕ) (p : Bool) :=
  if m = 2 then (if p then u12 else u02) else (if p then u13 else u03)

theorem passed (hm : m ∈ Icc 2 3) (p : Bool) :
    valid origin (base m) 64 (ctr m) = true ∧
    valid (target p) (side m p) 64 (join m p) = true ∧
    valid (upper m) (turn m p) 32 (endp m p) = true := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm; omega
  rcases he with rfl|rfl <;> cases p
  · exact ⟨cb2,cs02,cu02⟩
  · exact ⟨cb2,cs12,cu12⟩
  · exact ⟨cb3,cs03,cu03⟩
  exact ⟨cb3,cs13,cu13⟩

theorem center (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Willow.Close (Aster.smallLog (Aster.fixed m F y) Fir.origin) (view (ctr m) y) 2 (1/2^65) :=
  sound origin_ok (base_ok m) hy (Aster.center hp hy) (passed hp.order false).1

theorem shifted (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Willow.Close (Aster.smallLog (Aster.fixed m F y+shift m F (Myrica.site y) p) (Fir.target p))
      (view (join m p) y) 2 (1/2^65) :=
  sound (target_ok p) (side_ok m p) hy (Aster.side hp hy p) (passed hp.order p).2.1

theorem finalLog (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hd : Cotinus.window (Myrica.site y)) (p : Bool) :
    Willow.Close (Complex.logTaylor 33 (shift m F (Myrica.site y) p/Aster.upper m F y))
      (view (endp m p) y) 2 (1/2^65) :=
  sound (upper_ok m) (turn_ok m p) hy (endRatio hp hy hd p) (passed hp.order p).2.2

def delta (m : ℕ) (p : Bool) (y : ℝ) :=
  baseAt p y+view (join m p) y-view (ctr m) y

def deltaCode (m : ℕ) (p : Bool) :=
  sub (add (baseCode p) (first (join m p))) (first (ctr m))

theorem deltaCode_ok (m : ℕ) (p : Bool) : Represents (deltaCode m p) (2^103) (delta m p) :=
  sub_ok (add_ok (baseCode_ok p) (first_ok _)) (first_ok _)

theorem delta_ok (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Willow.Close (Aster.delta p (Aster.fixed m F y+shift m F (Myrica.site y) p) (Aster.fixed m F y))
      (delta m p y) 12 (1/2^63) := by
  have hh := ((approx hy p).add (shifted hp hy p)).sub (center hp hy)
  exact ⟨hh.exact.trans (by norm_num),hh.approx.trans (by norm_num),hh.gap.trans (by norm_num)⟩

end
end VortexM2.Cytisus
