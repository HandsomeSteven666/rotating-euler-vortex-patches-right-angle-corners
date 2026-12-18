import VortexM2.AcerMotion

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
def phase (h : ℝ) := polarUnit h^2

theorem phase_norm (h : ℝ) : ‖phase h‖ = 1 := by rw [phase,norm_pow,polarUnit_norm,one_pow]

theorem turn (hh : h ∈ Icc 0 (1/10^6)) :
    ‖phase h-1-2*I*(h:ℂ)‖ ≤ (2*h)^2 := by
  have he : phase h = Complex.exp (2*I*(h:ℂ)) := by
    rw [phase,Stem.polar_exp,sq,← Complex.exp_add]
    congr 1
    ring
  have hn : ‖2*I*(h:ℂ)‖ = 2*h := by
    rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hh.1,mul_one]
  rw [he,← hn]
  exact Complex.norm_exp_sub_one_sub_id_le (by rw [hn];linarith only [hh.2])

theorem angle (hh : h ∈ Icc 0 (1/10^6)) : ‖phase h-1‖ ≤ 3*h := by
  have hv := Willow.norm_le_norm_sub_add (phase h-1) (2*I*(h:ℂ))
  have hl := turn hh
  refine hv.trans ((add_le_add hl le_rfl).trans ?_)
  rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hh.1]
  linarith only [hh.1,mul_le_mul_of_nonneg_left hh.2 hh.1]

theorem front (hq : ‖Q‖ ≤ 1) : ‖first Q‖ ≤ 3/2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_one,Complex.norm_ofNat]
  linarith only [hq]

theorem back (hq : ‖Q‖ ≤ 1) : ‖next Q‖ ≤ 1 := by
  rw [next,norm_div,norm_neg,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<3)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow,Complex.norm_ofNat]
  linarith only [hq,pow_le_pow_left₀ (norm_nonneg _) hq 2]

end
end VortexM2.Acer
