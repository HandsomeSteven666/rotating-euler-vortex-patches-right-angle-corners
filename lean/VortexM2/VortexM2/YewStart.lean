import VortexM2.YewUpper

open Filter Set
namespace VortexM2.Yew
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

theorem start_bound (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) (d : ℝ) :
    ‖Ash.flux m 0 d start ((Oak.packet (Reed.packet m 0 y) 0 p).q start)‖ ≤
      12*start := by
  have hs : 0 < start := by norm_num [Lime.start]
  have hr := Reed.ranges (by decide : 0 < 4)
  have hl := (Real.le_log_iff_exp_le hs).mpr hr.1
  have hu := (Real.log_le_iff_le_exp hs).mpr (hr.2.1.trans hr.2.2)
  have hh := (Reed.norm (Reed.passed hp.order (by decide : 0 < 4) p).h
    ((Flax.verified (by decide : 0 < 4)).1.inside ⟨hl,hu⟩) hy).1
  have ht := (constant hp hy p).exact
  rw [Ash.flux,norm_mul,norm_pow,Ash.direction_norm,one_pow,one_mul]
  simp only [Oak.packet,Oak.retime,Reed.packet,Reed.witness,Function.comp_apply,Hazel.adjust,
    Real.exp_log hs,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ht hs.le) hh (norm_nonneg _) (by positivity)).trans
    (by norm_num [Lime.start])

theorem bottom (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (d : ℝ) :
    |Elm.bottom m (Oak.packet (Reed.packet m 0 y)) d| ≤ 1/10^15 := by
  rw [Elm.bottom]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans
    ((add_le_add (start_bound hp hy false d) (start_bound hp hy true d)).trans
      (by norm_num [Lime.start])))

end
end VortexM2.Yew
