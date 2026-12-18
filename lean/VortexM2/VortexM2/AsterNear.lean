import VortexM2.AsterBounds

open Filter Set
namespace VortexM2.Aster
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
variable {A U c : ℂ}

structure Near (A U : ℂ) : Prop where
  close : ‖A-U‖ ≤ 3/10
  high : 1/2 ≤ |U.im|
  min : 2/3 ≤ ‖U‖
  size : ‖U‖ ≤ 2

theorem Near.im (h : Near A U) : 1/5 ≤ |A.im| := by
  have hh := (Complex.abs_im_le_norm (A-U)).trans h.close
  rw [Complex.sub_im] at hh
  have hv := abs_sub_le U.im A.im 0
  rw [sub_zero,sub_zero,abs_sub_comm U.im A.im] at hv
  linarith only [hh,hv,h.high]

theorem Near.max (h : Near A U) : ‖A‖ ≤ 23/10 := by
  linarith only [norm_le_norm_add_norm_sub' A U,h.close,h.size]

theorem Near.ne (h : Near A U) : A ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/5)
    (h.im.trans (Complex.abs_im_le_norm _)))

theorem Near.move (h : Near A U) (hc : ‖c-1‖ ≤ 1/16) :
    log (c*A) = log A+log c := by
  have hh : ‖(c-1)*A‖ < |A.im| := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_mul hc h.max (norm_nonneg _) (by norm_num))
      (lt_of_lt_of_le (by norm_num) h.im)
  have hl := BoundaryLog.small_shift (hh.trans_le (Complex.abs_im_le_norm _)) (fun _ => hh)
  rw [show A+(c-1)*A=c*A by ring,mul_div_cancel_right₀ _ h.ne,add_sub_cancel] at hl
  exact sub_eq_iff_eq_add'.mp hl

theorem Near.local_log (h : Near A U) :
    log A = log U+log (1+(A-U)/U) := by
  have hh := BoundaryLog.small_shift (by linarith only [h.min,h.close] : ‖A-U‖ < ‖U‖)
    (fun _ => by linarith only [h.close,h.high])
  rw [add_sub_cancel] at hh
  exact sub_eq_iff_eq_add'.mp hh

def smallLog (A U : ℂ) := Complex.logTaylor 65 ((A-U)/U)


theorem Near.eval (h : Near A U) :
    ‖log A-(log U+smallLog A U)‖ ≤ 1/2^66 := by
  have hu : 0 < ‖U‖ := by linarith only [h.min]
  have he : ‖(A-U)/U‖ ≤ 1/2 := by
    rw [norm_div,div_le_iff₀ hu]
    linarith only [h.min,h.close]
  rw [h.local_log,add_sub_add_left_eq_sub,smallLog]
  have hh := Complex.norm_log_sub_logTaylor_le 64 (z:=(A-U)/U) (by linarith only [he])
  have ht := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2)
    (by linarith only [he] : 1/2 ≤ 1-‖(A-U)/U‖)
  have hi : (1-‖(A-U)/U‖)⁻¹ ≤ 2 := by
    rw [← one_div]
    exact ht.trans (by norm_num)
  refine hh.trans ?_
  have hn : 0 < 1-‖(A-U)/U‖ := by linarith only [he]
  rw [div_le_iff₀ (by positivity)]
  push_cast
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) he 65) hi (inv_pos.mpr hn).le
    (by positivity)).trans (by norm_num)

open Yew (Ratio)
theorem stable (h : Near Z U) (he : ‖2*Z-W‖ ≤ 1/2^68) :
    Ratio ((Z-U)/U) (2*U) (W-2*U) := by
  have hn : U ≠ 0 := norm_pos_iff.mp (by linarith only [h.min])
  constructor
  · rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
    linarith only [h.close,h.min]
  · rw [norm_mul,Complex.norm_ofNat]
    linarith only [h.min]
  rw [show 2*U*((Z-U)/U)-(W-2*U) = 2*Z-W by
    field_simp
    ring]
  exact he

end
end VortexM2.Aster
