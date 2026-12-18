import VortexM2.ReedResidual

open Filter Set
namespace VortexM2.Reed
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

open Flax (band)
structure Pass (m j : ℕ) (p : Bool) (z : Tile) : Prop where
  d : valid 4 z.d = true
  h : valid 2 z.h = true
  f : check (first m j p z) = true
  g : check (second m j p z) = true

variable {z : Tile} {b₀ : Bool}

def witness (j : ℕ) (z : Tile) (y : ℝ) (T : ℂ) : Witness :=
  ⟨fun t => z.d.val (Flax.coord (band j) t) y,
   fun t => Hazel.adjust (Real.exp t) T (z.h.val (Flax.coord (band j) t) y)⟩

theorem variation (j : ℕ) (h : Pair) (t y : ℝ) :
    HasDerivAt (fun s => h.val (Flax.coord (band j) s) y)
      (velocity j h (Flax.coord (band j) t) y) t := by
  let q := band j
  have hd : HasDerivAt (fun s => (Flax.coord q s+1)/2) (16/(q.span:ℝ)) t := by
    have hq : HasDerivAt (Flax.coord q) (32/(q.span:ℝ)) t := by
      simpa [Flax.coord] using ((((hasDerivAt_id' t).const_mul (32:ℝ)).sub_const
        (q.mid:ℝ)).div_const (q.span:ℝ))
    convert (hq.add_const 1).div_const 2 using 1
    ring
  have hf := (h.derive ((Flax.coord q t+1)/2) y).scomp t hd
  have he (s : ℝ) : coord ((Flax.coord q s+1)/2) = Flax.coord q s := by rw [coord];ring
  simp only [Function.comp_def,he,Complex.real_smul] at hf
  push_cast at hf
  exact hf

theorem adjust_deriv (j : ℕ) (z : Tile) (t y : ℝ) (T : ℂ) :
    let x := Flax.coord (band j) t
    HasDerivAt (witness j z y T).q
      (Hazel.adjust (Real.exp t) T (z.h.val x y+velocity j z.h x y)) t := by
  have hf := (((Real.hasDerivAt_exp t).ofReal_comp.neg).mul_const T).mul (variation j z.h t y)
  convert hf using 1
  rw [Hazel.adjust,mul_add]

theorem vel_bound (hj : j < 4) {h : Pair} (hh : ‖h.grad x y‖ ≤ 16) :
    ‖velocity j h x y‖ ≤ 16 := by
  have hv := (Flax.verified hj).1
  rw [velocity,norm_mul,norm_div,← Complex.ofReal_intCast (band j).span,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv.pos,show ‖(16:ℂ)‖ = 16 by norm_num]
  exact (mul_le_mul ((div_le_one hv.pos).mpr hv.span) hh (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)

theorem sound (hp : Profile m F M) (hj : j < 4) (hc : Pass m j b₀ z)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    Oak.Check (witness j z y (Willow.shiftAt m b₀ y)) m 0 F (Willow.phase y)
      (Flax.step (band j) x) b₀ (1/2^59) (1/2^52) := by
  have hi := Flax.inputs hp hj hx hy b₀
  have hD := norm hc.d hx hy
  have hH := norm hc.h hx hy
  have hu : ‖z.h.val x y‖ ≤ 4 := hH.1.trans (by norm_num)
  have hd : ‖z.d.val x y‖ ≤ 8 := hD.1.trans (by norm_num)
  have hf := sharp hj (first_ok hp.order hj b₀ hc.d) hc.f hx hy
  have hg := sharp hj (second_ok hp.order hj b₀ hc.d hc.h) hc.g hx hy
  simp only [Oak.Check,Flax.step,Real.log_exp]
  refine ⟨_,_,variation j z.d (Flax.tau (band j) x) y,adjust_deriv j z _ y _,?_⟩
  simp only [witness,(Flax.verified hj).1.coordinate]
  exact ⟨Flax.front hi hd ((vel_bound hj hD.2).trans (by norm_num)) hf,
    Flax.back hi hd (Flax.adjust_bound hi.step hi.offset.approx hu)
      (Flax.recover hi.step hi.offset.approx hu (vel_bound hj hH.2) hg)⟩

end
end VortexM2.Reed
