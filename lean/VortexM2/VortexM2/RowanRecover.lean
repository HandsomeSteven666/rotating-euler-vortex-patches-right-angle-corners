import VortexM2.RowanResidual

open Filter Set
namespace VortexM2.Rowan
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

open Willow (shiftAt angle_close shift_close small Close close same norm_slope norm_vector)
open Hazel (Tile Pair valid adjust)
variable {tile : Tile} {p₀ : Bool}

structure Pass (m : ℕ) (p : Bool) (z : Tile) : Prop where
  d : Hazel.valid z.d = true
  h : Hazel.valid z.h = true
  f : check (first m p z) = true
  g : check (second m p z) = true

def witness (z : Tile) (y : ℝ) (T : ℂ) : Witness :=
  ⟨fun t => z.d.val (coord t) y/Real.exp t,
   fun t => adjust (Real.exp t) T (z.h.val (coord t) y)⟩

theorem variation (h : Pair) (t y : ℝ) :
    HasDerivAt (fun s => h.val (coord s) y) (velocity h (coord t) y) t := by
  have hd : HasDerivAt (fun s => (coord s+1)/2) (8/21) t := by
    have hq : HasDerivAt coord (16/21) t := by
      simpa using ((((hasDerivAt_id' t).const_mul 16).sub_const 53).div_const 21)
    convert (hq.add_const 1).div_const 2 using 1
    norm_num
  have hf := (h.derive ((coord t+1)/2) y).scomp t hd
  have he (s : ℝ) : Hazel.coord ((coord s+1)/2) = coord s := by rw [Hazel.coord];ring
  simp only [Function.comp_def,he,Complex.real_smul] at hf
  push_cast at hf
  exact hf

theorem derivatives (z : Tile) (t y : ℝ) (T : ℂ) :
    HasDerivAt (witness z y T).p
      ((velocity z.d (coord t) y-z.d.val (coord t) y)/Real.exp t) t ∧
    HasDerivAt (witness z y T).q
      (adjust (Real.exp t) T (z.h.val (coord t) y+velocity z.h (coord t) y)) t := by
  have hx := (Real.hasDerivAt_exp t).ofReal_comp
  constructor
  · have hn : (Real.exp t:ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos t).ne'
    convert (variation z.d t y).div hx hn using 1
    field_simp [hn]
    ring
  convert (hx.neg.mul_const T).mul (variation z.h t y) using 1
  rw [adjust,mul_add]

theorem verify (hp : Profile m F M) (hc : Pass m p₀ tile)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) (hs : step x ≤ 96) :
    Oak.Check (witness tile y (shiftAt m p₀ y)) m 0 F (Willow.phase y) (step x) p₀
      (1/2^59) (1/2^52) := by
  have hi := inputs hp hx hy hs p₀
  have hD := Hazel.norm hc.d hx hy
  have hH := Hazel.norm hc.h hx hy
  have ht : ‖velocity tile.d x y‖ ≤ 16 := by
    rw [velocity,norm_mul,norm_div]
    norm_num
    linarith only [hD.2]
  have hf := sharp (first_ok hp.order p₀ hc.d) hc.f hx hy
  have hg := sharp (second_ok hp.order p₀ hc.d hc.h) hc.g hx hy
  have hv := derivatives tile (inner x) y (shiftAt m p₀ y)
  rw [coordinate] at hv
  simp only [Oak.Check,step,Real.log_exp]
  refine ⟨_,_,hv.1,hv.2,?_⟩
  simp only [witness,coordinate]
  exact ⟨front hi hD.1 ht hf,back hi hD.1 hH.1 hg⟩

end
end VortexM2.Rowan
