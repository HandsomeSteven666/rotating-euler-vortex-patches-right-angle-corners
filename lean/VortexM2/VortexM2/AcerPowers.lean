import VortexM2.AcerVectors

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

def moment (n : ℕ) (V : ℂ) := (-Maple.pick false V)^n+(-Maple.pick true V)^n

theorem cancel : moment 2 (linear 1) = 0 := by
  apply Complex.ext <;> norm_num [moment,Maple.pick,linear,pow_two,Complex.mul_re,Complex.mul_im]

theorem power_err (hp : Profile m F M) (hd : tiny d) (p : Bool) :
    ‖(-Maple.pick p (Maple.vector m F d))^2-(-Maple.pick p (linear 1))^2‖ ≤ 1/2 := by
  rw [neg_sq,neg_sq,sq_sub_sq,norm_mul,Maple.pick_sub,Maple.pick_norm]
  have h := norm_add_le (Maple.pick p (Maple.vector m F d)) (Maple.pick p (linear 1))
  rw [Maple.pick_norm,Maple.pick_norm] at h
  exact (mul_le_mul (h.trans (add_le_add (short hp hd) baseline)) (near hp hd)
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem second (hp : Profile m F M) (hd : tiny d) :
    ‖moment 2 (Maple.vector m F d)‖ ≤ 1 := by
  rw [← sub_zero (moment _ _),← cancel,moment,moment,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (power_err hp hd false) (power_err hp hd true)).trans
    (by norm_num))

theorem third (hp : Profile m F M) (hd : tiny d) :
    ‖moment 3 (Maple.vector m F d)‖ ≤ 9 := by
  unfold moment
  refine (norm_add_le _ _).trans ?_
  simp only [norm_pow,norm_neg,Maple.pick_norm]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (short hp hd) 3]

theorem gap (hp : Profile m F M) (hd : tiny d) (p : Bool) :
    1-vertex m F d p = (↑(d/m:ℝ):ℂ)*shift m F d p := by
  have hn : (↑(d/m:ℝ):ℂ) ≠ 0 := by exact_mod_cast (hd.ratio hp.order.1).1.ne'
  have he : (1-vertex m F d p)/(↑(d/m:ℝ):ℂ) = shift m F d p := by
    cases p <;> simp [shift,Maple.pick,Maple.vector,vertex,← neg_div,neg_sub]
  rw [← he,mul_div_cancel₀ _ hn]

end
end VortexM2.Acer
