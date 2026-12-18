import VortexM2.FirMove

open Filter Set
namespace VortexM2.Fir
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

open Complex (log)

theorem origin_im : origin.im < 0 := by norm_num [origin,Aspen.linear,Complex.div_ofNat_im]
theorem origin_ne : origin ≠ 0 := fun h => origin_im.ne (by rw [h,Complex.zero_im])

theorem positive_center :
    log (target true)-log origin = (Real.pi:ℂ)*I := by
  have he : target true = (-1)*origin := by
    simp [target,origin,Maple.pick]
    ring
  have hh : (-1:ℂ).arg+origin.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_neg_one]
    constructor <;> linarith only [Complex.arg_neg_iff.mpr origin_im,
      Complex.neg_pi_lt_arg origin,Real.pi_pos]
  rw [he,Complex.log_mul (by norm_num) origin_ne hh,add_sub_cancel_right,
    Complex.log_neg_one]

def offset : ℂ := -I/2

theorem offset_norm : ‖offset‖ = 1/2 := by
  rw [offset,norm_div,norm_neg,Complex.norm_I,Complex.norm_ofNat]

theorem negative_center :
    log (target false)-log origin =
      (Real.log 2:ℂ)+(Real.pi:ℂ)/2*I+log (1+offset) := by
  let z := ((2:ℝ):ℂ)*(I*origin)
  have hz : z ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero origin_ne)
  have hr : z.re = 1 := by
    norm_num [z,origin,Aspen.linear,Complex.div_ofNat_im]
  have he : target false = z+offset*z := by
    apply Complex.ext <;> norm_num [z,origin,offset,Aspen.linear,target,Maple.pick,
      Complex.div_ofNat_im,Complex.div_ofNat_re]
  have hv : ‖offset*z‖ < ‖z‖ := by
    rw [norm_mul,offset_norm]
    linarith only [norm_pos_iff.mpr hz]
  have hf := BoundaryLog.small_shift hv (fun hn => by linarith only [hr,hn])
  rw [mul_div_cancel_right₀ _ hz] at hf
  have hh : I.arg+origin.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_I]
    constructor <;> linarith only [Complex.arg_neg_iff.mpr origin_im,
      Complex.neg_pi_lt_arg origin,Real.pi_pos]
  have hu : log z = (Real.log 2:ℂ)+((Real.pi:ℂ)/2*I+log origin) := by
    rw [show z = ((2:ℝ):ℂ)*(I*origin) from rfl,Complex.log_ofReal_mul two_pos
      (mul_ne_zero Complex.I_ne_zero origin_ne),Complex.log_mul Complex.I_ne_zero origin_ne hh,
      Complex.log_I]
  rw [he,sub_eq_iff_eq_add.mp hf,hu]
  ring

def base (p : Bool) : ℂ :=
  if p then (Real.pi:ℂ)*I
  else (Real.log 2:ℂ)+(Real.pi:ℂ)/2*I+Complex.logTaylor 81 offset

theorem base_bound (p : Bool) : ‖log (target p)-log origin-base p‖ ≤ 1/2^80 := by
  cases p
  · rw [negative_center,base,if_neg (by decide),add_sub_add_left_eq_sub]
    refine (Complex.norm_log_sub_logTaylor_le 80 (z:=offset)
      (by rw [offset_norm];norm_num)).trans ?_
    rw [offset_norm]
    norm_num
  rw [positive_center,base,if_pos rfl,sub_self,norm_zero]
  positivity

end
end VortexM2.Fir
