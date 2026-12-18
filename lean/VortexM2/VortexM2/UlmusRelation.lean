import VortexM2.UlmusBranch

open Filter Set
namespace VortexM2.Ulmus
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

open BoundaryLog (Small ratio series piece)
open Lens (root)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}
open Acer (quotient denom)
theorem relation (hp : Profile m F M) (hs : range s) (hk : k ∈ Ico 1 m) :
    let v := Maple.vector m F s
    let Q := quotient m k F s
    denom (root m k) (s/m) v * Q = 1 ∧ ‖Q‖ ≤ 1 := by
  have hh := Elm.separated (Ash.direction_norm m k s) (quadrant hp.order hk hs)
    (show 0 ≤ rad m (F s) from (Real.exp_pos _).le)
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le hh)
  have h : (rad m (F s):ℂ)-Clover.direction m k s =
      Clover.direction m k s*denom (root m k) (s/m) (Maple.vector m F s) := by
    rw [denom,mul_sub,mul_one,Ash.rebuild hp.order.1 hs.1,Ash.direction_eq]
    congr 1
    rw [show ∀ a b c d : ℂ, a*b*(c*d)=a*c*(b*d) by intros;ring,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Lens.root_norm,one_pow,Complex.ofReal_one,one_mul,Maple.recover]
  dsimp only [quotient]
  constructor
  · rw [← mul_div_assoc,mul_comm,← h,div_self hn]
  rw [norm_div,Ash.direction_norm]
  exact div_le_self zero_le_one hh

end
end VortexM2.Ulmus
