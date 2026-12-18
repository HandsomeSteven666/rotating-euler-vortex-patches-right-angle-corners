import VortexM2.WisteriaBounds

open Filter Set
namespace VortexM2.Wisteria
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
open Cotinus (window)
open Maple (vector)
open Sorbus (time)
variable {C D Q W₀ T₀ : ℂ} {B₀ B₁ : ℕ → ℂ} {δ : ℝ}

theorem identity (hm : 2 ≤ m) (hs : 0 < s) (F : ℝ → ℝ) :
    (rad m (F s):ℂ)-Clover.direction m 0 s =
      Clover.direction m 0 s*((↑(s/m:ℝ):ℂ)*vector m F s) := by
  rw [Maple.zero_direction,← Maple.recover m F s,← Ash.rebuild hm hs,mul_add,mul_one,
    add_sub_cancel_left]

theorem lengths (hm : 2 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (F : ℝ → ℝ) :
    ‖(rad m (F s):ℂ)-Clover.direction m 0 s‖ = s/m*‖vector m F s‖ := by
  have hn : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [identity hm hs.1,norm_mul,Ash.direction_norm,one_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (div_pos hs.1 hn)]

theorem vec_low (hm : 2 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (F : ℝ → ℝ) :
    5/8 ≤ ‖vector m F s‖ := by
  have hh := Sap.distance hm (show 0 < m by omega) hs
    (show 0 ≤ rad m (F s) from (Real.exp_pos _).le)
  change 5/8*(s/m) ≤ ‖(rad m (F s):ℂ)-Clover.direction m 0 s‖ at hh
  rw [lengths hm hs,mul_comm] at hh
  exact le_of_mul_le_mul_left hh (div_pos hs.1 (by exact_mod_cast (show 0 < m by omega)))

structure Band (d x : ℝ) : Prop where
  win : window d
  time : Sap.time d ≤ 9
  mem : x ∈ Icc (Real.exp 2) 96

theorem Band.left (h : Band d x) : 73/10 ≤ x := by
  have he : (271/100:ℝ)^2 ≤ Real.exp 2 := by
    rw [show (2:ℝ) = (2:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
  linarith only [h.mem.1,he]

theorem Band.xpos (h : Band d x) : 0 < x := (Real.exp_pos _).trans_le h.mem.1
theorem Band.phase (h : Band d x) : d*x ∈ Ioc 0 Real.pi :=
  h.win.inner ⟨(by norm_num [Lime.start] : start ≤ 73/10).trans h.left,h.mem.2⟩

theorem Band.outer (h : Band d x) : Sap.time d ∈ Ioc (1:ℝ) 9 := by
  have hl : Real.log 96 ≤ Sap.time d := by
    rw [Sap.time,le_sub_iff_add_le,← Real.log_mul (by norm_num) h.win.1.ne']
    exact Real.log_le_log (mul_pos (by norm_num) h.win.1) (by linarith only [h.win.2])
  exact ⟨by linarith only [hl,Graded.ninety_six.1],h.time⟩

theorem Band.floor (h : Band d x) (hp : Profile m F M) :
    8 ≤ x*‖vector m F (d*x)‖ := by
  rcases le_or_gt 13 x with hl|hl
  · exact (show (8:ℝ) ≤ 13*(5/8) by norm_num).trans
      (mul_le_mul hl (vec_low hp.order.1 h.phase F) (by norm_num) h.xpos.le)
  have hi : Sap.time (d*x) ∈ Ioc (1:ℝ) 9 := by
    refine ⟨?_,?_⟩
    · rw [Sap.time,lt_sub_iff_add_lt,← Real.log_exp 1,← Real.log_mul
        (Real.exp_pos _).ne' h.phase.1.ne']
      apply Real.log_lt_log (mul_pos (Real.exp_pos _) h.phase.1)
      refine (mul_le_mul Atlas.exp_one (mul_le_mul_of_nonneg_left hl.le h.win.1.le)
        h.phase.1.le (by norm_num)).trans_lt ?_
      linarith only [h.win.2,Real.pi_pos]
    rw [Aspen.time_scale h.win.1 h.xpos]
    exact (sub_le_self _ (Real.log_nonneg (by linarith only [h.left]))).trans h.time
  exact (show (8:ℝ) ≤ 73/10*(11/10) by norm_num).trans
    (mul_le_mul h.left (vector_bounds hp h.phase.1 hi).1 (by norm_num) h.xpos.le)

end
end VortexM2.Wisteria
