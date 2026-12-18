import VortexM2.AcerTransfer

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

theorem two : root 2 1 = -1 := by
  rw [Lens.root_eq]
  apply Complex.ext <;> norm_num [polarUnit,Orbit.angle,show 2*Real.pi/2 = Real.pi by ring]

theorem three_pair : root 3 2 = conj (root 3 1) ∧ conj (root 3 1) = -1-root 3 1 := by
  rw [Lens.root_eq,Lens.root_eq]
  constructor <;> apply Complex.ext
  all_goals
    simp only [polarUnit,Orbit.angle,add_zero,Complex.conj_re,Complex.conj_im,
      show 2*Real.pi*↑(1:ℕ)/↑(3:ℕ) = Real.pi-Real.pi/3 by push_cast;ring,
      show 2*Real.pi*↑(2:ℕ)/↑(3:ℕ) = Real.pi/3+Real.pi by push_cast;ring,
      Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_add_pi,Real.sin_add_pi,
      Real.cos_pi_div_three,Real.sin_pi_div_three]
  all_goals norm_num

theorem cyclotomic (hω : ‖ω‖ = 1) (hc : conj ω = -1-ω) :
    ω^2+ω+1 = 0 := by
  have h := Complex.mul_conj ω
  rw [hc,Complex.normSq_eq_norm_sq,hω,one_pow,Complex.ofReal_one] at h
  linear_combination -h

theorem third_inverse (hω : ‖ω‖ = 1) (hc : conj ω = -1-ω) :
    initial ω = (ω-1)/3 := by
  have h : (conj ω-1)*((ω-1)/3) = 1 := by
    rw [hc]
    linear_combination -1/3 * cyclotomic hω hc
  exact (eq_inv_of_mul_eq_one_right h).symm

theorem factors (hω : ‖ω‖ = 1) (hc : conj ω = -1-ω) :
    ω^2*first (initial ω) = 5*ω/6+7/6 ∧
    ω^2*slope ω = ω*(1/3+2*I)+1/3+8*I/3 ∧
    ω^2*next (initial ω) = -2*ω/9-1/3 := by
  have he := cyclotomic hω hc
  simp only [slope,first,next,velocity,third_inverse hω hc,hc,linear,Complex.ofReal_one]
  refine ⟨?_,?_,?_⟩
  · linear_combination (ω/3-7/6)*he
  · linear_combination
      (2*I*ω/3-8*I/3+ω^3*(-I/9-1/9)+ω^2*(2*I/9+2/9)-1/3)*he
  linear_combination (-ω^2/27-ω/9+1/3)*he

end
end VortexM2.Acer
