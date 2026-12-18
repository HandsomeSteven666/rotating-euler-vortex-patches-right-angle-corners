import VortexM2.LarchExponential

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
structure Inputs (e x : ℝ) (V T G X V₀ T₀ G₀ : ℂ) : Prop where
  angle : Close e 0 (1/2^105) (1/2^105)
  step : Close x X 8 (1/2^98)
  vector : Close V V₀ 3 (1/2^76)
  offset : Close T T₀ 3 (1/2^76)
  slope : Close G G₀ 5 (1/2^78)

theorem inputs (b : Bool) (hp : Profile m F M) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (p : Bool) :
    Inputs (Willow.phase y/m) (step b x) (Maple.vector m F (site b x y))
      (shift m F (Willow.phase y) p) ((Maple.slope (Sepal.source m) (site b x y):ℂ)+I)
      (Stem.poly (coeff b) x) (vector m b x y) (shiftAt m p y) (factor m b x y) := by
  have hd := small hy
  have hx' := step_mem b hx
  have hs : late (site b x y) :=
    ⟨mul_pos hd.1 hx'.1,(mul_le_mul hd.2 hx'.2 hx'.1.le (by norm_num)).trans (by norm_num)⟩
  refine ⟨angle_close hp.order hy,?_,close (norm_vector hp hs)
    (vector_error hp.near hx hy) (by norm_num),?_,?_⟩
  · refine close (α:=15/2) ?_ ?_ (by norm_num)
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx'.1]
      exact hx'.2
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact step_error b hx
  · refine close (α:=5/2) ?_ (shift_close hp hy p) (by norm_num)
    rw [shift,norm_neg,Maple.pick_norm]
    exact norm_vector hp ⟨hd.1,hd.2.trans (by norm_num)⟩
  refine close (α:=4) ?_ ?_ (by norm_num)
  · refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I]
    linarith only [norm_slope m hs.phase]
  rw [factor,add_sub_add_right_eq_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_sub_comm]
  exact slope_error hp.order hx hy

end
end VortexM2.Larch
