import VortexM2.RowanDecay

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
def factor (m : ℕ) (x y : ℝ) : ℂ := ((g m).atPoint x y:ℂ)+I

structure Inputs (e x : ℝ) (V T G Y V₀ T₀ G₀ : ℂ) : Prop where
  pos : 0 < x
  high : ‖(x:ℂ)‖ ≤ 96
  angle : Close ((e:ℂ)*x) 0 (96/2^105) (96/2^105)
  decay : Close (↑(x⁻¹:ℝ)) Y (1/4) (1/2^96)
  vector : Close V V₀ 3 (1/2^76)
  offset : Close T T₀ 3 (1/2^76)
  slope : Close G G₀ 5 (1/2^78)

theorem inputs (hp : Profile m F M) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (hs : step x ≤ 96) (p : Bool) :
    Inputs (Willow.phase y/m) (step x) (Maple.vector m F (site x y))
      (shift m F (Willow.phase y) p) ((Maple.slope (Sepal.source m) (site x y):ℂ)+I)
      (inv x) (vector m x y) (shiftAt m p y) (factor m x y) := by
  have hd := small hy
  have hn : 0 < step x := Real.exp_pos _
  have hl : 5 ≤ step x := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (box hx).1)
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    have he : 5/2 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    exact le_trans (by norm_num) (mul_le_mul he he (by norm_num) (Real.exp_pos _).le)
  have hv : late (site x y) :=
    ⟨mul_pos hd.1 hn,(mul_le_mul hd.2 hs hn.le (by norm_num)).trans (by norm_num)⟩
  have h₁ : ‖(step x:ℂ)‖ ≤ 96 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn];exact hs
  refine ⟨hn,h₁,?_,?_,close (norm_vector hp hv) (vector_error hp.near hx hy)
    (by norm_num),?_,?_⟩
  · have he := (angle_close hp.order hy).exact
    have hh : ‖(↑(Willow.phase y/m:ℝ):ℂ)*step x‖ ≤ 96/2^105 := by
      rw [norm_mul]
      exact (mul_le_mul he h₁ (norm_nonneg _) (by norm_num)).trans (by norm_num)
    exact ⟨hh,by norm_num,by rwa [sub_zero]⟩
  · refine close (α:=1/5) ?_ ?_ (by norm_num)
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hl
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
      step,← Real.exp_neg]
    exact decay_error hx
  · refine close (α:=5/2) ?_ (shift_close hp hy p) (by norm_num)
    rw [shift,norm_neg,Maple.pick_norm]
    exact norm_vector hp ⟨hd.1,hd.2.trans (by norm_num)⟩
  refine close (α:=4) ?_ ?_ (by norm_num)
  · refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I]
    linarith only [norm_slope m hv.phase]
  rw [factor,add_sub_add_right_eq_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_sub_comm]
  exact slope_error hp.order hx hy

end
end VortexM2.Rowan
