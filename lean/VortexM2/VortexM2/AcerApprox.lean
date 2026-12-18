import VortexM2.AcerTurn

open Filter Set
namespace VortexM2.Acer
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

open Aspen (linear)
open BoundaryLog (Small ratio series piece)
open Lens (root)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}

variable {Q : ℂ}
def slope (ω : ℂ) := velocity ω+2*I*first (initial ω)
def line (ω : ℂ) (h : ℝ) := first (initial ω)+(h:ℂ)*slope ω

theorem Model.front (v : Model ω V Q h) :
    ‖phase h*first Q-line ω h‖ ≤ 13/100*h := by
  have he : phase h*first Q-line ω h =
      (phase h-1-2*I*(h:ℂ))*first Q+2*I*(h:ℂ)*(Q-initial ω)+
        (Q-initial ω-(h:ℂ)*velocity ω) := by
    unfold line slope first
    ring
  have hh := v.step.1
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) v.affine).trans ?_)
  rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh]
  have hs := mul_le_mul (turn v.step) (Acer.front v.cap) (norm_nonneg _) (by positivity)
  have hu := mul_le_mul_of_nonneg_left v.displacement (show (0:ℝ) ≤ 2*1*h by positivity)
  linarith only [hs,hu,hh,mul_le_mul_of_nonneg_left v.step.2 hh]

theorem Model.next (v : Model ω V Q h) :
    ‖Acer.next Q-Acer.next (initial ω)‖ ≤ 3*h := by
  have he : Acer.next Q-Acer.next (initial ω) =
      -((Q-initial ω)*(2+Q+initial ω))/3 := by unfold Acer.next;ring
  have hu : ‖2+Q+initial ω‖ ≤ 4 := by
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) v.start).trans ?_)
    rw [Complex.norm_ofNat]
    linarith only [v.cap]
  have hh := v.step.1
  rw [he,norm_div,norm_neg,norm_mul,Complex.norm_ofNat]
  linarith only [mul_le_mul v.displacement hu (norm_nonneg _) (by positivity),hh]

theorem Model.back (v : Model ω V Q h) :
    ‖phase h*Acer.next Q-Acer.next (initial ω)‖ ≤ 6*h := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Acer.next Q) _).trans
    ((add_le_add le_rfl v.next).trans ?_)
  rw [← sub_one_mul,norm_mul]
  have hh := v.step.1
  exact (add_le_add (mul_le_mul (angle v.step) (Acer.back v.cap)
    (norm_nonneg _) (by positivity)) le_rfl).trans_eq (by ring)

end
end VortexM2.Acer
