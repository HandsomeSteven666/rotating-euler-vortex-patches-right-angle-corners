import VortexM2.LarchResidual

open Filter Set
namespace VortexM2.Larch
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

open Willow (shiftAt phase angle_close shift_close small Close close same norm_slope norm_vector)
open Hazel (Tile Pair coord adjust reduced valid check)

variable {tile : Tile} {p₀ side : Bool} {G₀ D H dH : ℂ}

theorem adjust_bound (hx : Close x X 8 (1/2^98)) (ht : ‖T‖ ≤ 3)
    (hh : ‖H‖ ≤ 16) : ‖adjust x T H‖ ≤ 512 := by
  rw [adjust,norm_mul,norm_mul,norm_neg]
  exact (mul_le_mul (mul_le_mul hx.exact ht (norm_nonneg _) (by norm_num)) hh
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem recover (hx : Close x X 8 (1/2^98)) (ht : ‖T‖ ≤ 3)
    (hh : ‖H‖ ≤ 16) (hd : ‖dH‖ ≤ 64)
    (hr : ‖reduced X V T G₀ D H dH‖ ≤ 1/2^62) :
    ‖Willow.second X V T G₀ D (adjust x T (H+dH))‖ ≤ 1/2^53 := by
  rw [show Willow.second X V T G₀ D (adjust x T (H+dH)) =
      (-X)*T*reduced X V T G₀ D H dH+((x:ℂ)-X)*T*(H+dH) by
    simp only [Willow.second,reduced,adjust];ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_neg]
  have h₁ := mul_le_mul (mul_le_mul hx.approx ht (norm_nonneg _) (by norm_num)) hr
    (norm_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (mul_le_mul hx.gap ht (norm_nonneg _) (by norm_num))
    ((norm_add_le _ _).trans (add_le_add hh hd)) (norm_nonneg _) (by norm_num)
  exact (add_le_add h₁ h₂).trans (by norm_num)

def param (b : Bool) (t : ℝ) := coord (t-base b)
def witness (b : Bool) (z : Tile) (y : ℝ) (T : ℂ) : Witness :=
  ⟨fun t => z.d.val (param b t) y,
   fun t => adjust (Real.exp t) T (4*z.h.val (param b t) y)⟩

theorem variation (b : Bool) (h : Pair) (t y : ℝ) :
    HasDerivAt (fun s => h.val (param b s) y) (h.grad (param b t) y) t := by
  have hd : HasDerivAt (fun s => s-base b) 1 t := (hasDerivAt_id' t).sub_const _
  simpa only [Function.comp_def,one_smul,param] using (h.derive (t-base b) y).scomp t hd

theorem adjust_deriv (b : Bool) (z : Tile) (t y : ℝ) (T : ℂ) :
    HasDerivAt (witness b z y T).q
      (adjust (Real.exp t) T (4*z.h.val (param b t) y+4*z.h.grad (param b t) y)) t := by
  have hf := (((Real.hasDerivAt_exp t).ofReal_comp.neg).mul_const T).mul
    ((variation b z.h t y).const_mul (4:ℂ))
  convert hf using 1
  rw [adjust,mul_add]

structure Pass (m : ℕ) (b p : Bool) (z : Tile) : Prop where
  d : valid z.d = true
  h : valid z.h = true
  f : check (first m b p z) = true
  g : check (second m b p z) = true

theorem param_eq (b : Bool) (x : ℝ) : param b (tau b x) = x := by
  rw [param,tau,coord,Alder.inner]
  ring

theorem recover_check (hp : Profile m F M) (hc : Pass m side p₀ tile)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    Oak.Check (witness side tile y (shiftAt m p₀ y)) m 0 F (Willow.phase y) (step side x) p₀
      (1/2^59) (1/2^52) := by
  have hi := inputs side hp hx hy p₀
  have hD := Hazel.norm hc.d hx hy
  have hH := Hazel.norm hc.h hx hy
  have hv : ‖4*tile.h.val x y‖ ≤ 16 := by
    rw [norm_mul]
    norm_num
    linarith only [hH.1]
  have ht : ‖4*tile.h.grad x y‖ ≤ 64 := by
    rw [norm_mul]
    norm_num
    linarith only [hH.2]
  have hf := sharp (first_ok hp.order side p₀ hc.d) hc.f hx hy
  have hg := (second_ok hp.order side p₀ hc.d hc.h).small hc.g hx hy
  simp only [Oak.Check,step,Real.log_exp]
  refine ⟨_,_,variation side tile.d (tau side x) y,adjust_deriv _ _ _ _ _,?_⟩
  simp only [witness,param_eq]
  exact ⟨front hi hD.1 hD.2 hf,back hi hD.1 (adjust_bound hi.step hi.offset.approx hv)
    (recover hi.step hi.offset.approx hv ht hg)⟩

end
end VortexM2.Larch
