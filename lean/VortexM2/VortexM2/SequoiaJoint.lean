import VortexM2.SequoiaCuts

open Filter Set
namespace VortexM2.Sequoia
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

open Laurel (band)
open Ginkgo (Rows Pair Tile unpack entry packet data)
open Willow (edge)

theorem changed {u v : Pair} (hz : ‖u.val 1 y‖ ≤ 4)
    (hc : plain Rowan.pivot u v = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖u.val 1 y-v.val (-1) y/Real.exp 2‖ ≤ 1/2^79 := by
  have hr : ‖(Rowan.anchor:ℂ)*u.val 1 y-v.val (-1) y‖ ≤ 1/2^80 := plain_ok hc hy
  have hx : (Real.exp 2:ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos 2).ne'
  rw [sub_div' hx,mul_comm (u.val 1 y),norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  have hh : 2 ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2:ℝ)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add le_rfl hr).trans ?_)
  rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  linarith only [mul_le_mul Rowan.anchor_close hz (norm_nonneg _) (by norm_num),hh]

theorem boundary (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hj : j < 7) (hn : j ≠ 3) (p : Bool) :
    let x := cut (j+1)
    let u := Oak.packet (packet m j y) 0 p
    let v := Oak.packet (packet m (j+1) y) 0 p
    ‖u.p x-v.p x‖ ≤ 1/2^79 ∧ ‖u.q x-v.q x‖ ≤ 1/2^75 := by
  have he := passed hp.order hj hn p
  rw [aligned,Bool.and_eq_true] at he
  obtain ⟨hx,ha,hx'⟩ := walls hj hn
  have hl : Flax.coord (band j) (Real.log (cut (j+1))) = 1 := by
    rw [hx,Real.log_exp,Flax.hi,Ginkgo.coordinate]
  have hr : Flax.coord (band (j+1)) (Real.log (cut (j+1))) = -1 := by
    rw [hx,Real.log_exp,ha,Flax.lo,Ginkgo.coordinate]
  have hpos : 0 < cut (j+1) := by rw [hx];exact Real.exp_pos _
  simp only [Oak.packet,Oak.retime,packet,Ginkgo.witness,Function.comp_apply,
    Laurel.scale,Laurel.point,Flax.step,Ginkgo.inverse,Real.exp_log hpos,if_neg (show j ≠ 7 by omega)]
  simp only [hl,hr]
  constructor
  · unfold factor at he
    by_cases h : j = 6
    · rw [if_pos h] at he
      rw [if_pos (show j+1 = 7 by omega),show cut (j+1) = Real.exp 2 by rw [h];rfl]
      exact changed (Ginkgo.val_d hp.order (by omega : j < 8) p
        (show 1 ∈ Icc (-1:ℝ) 1 by norm_num) hy) he.1 hy
    rw [if_neg h] at he
    rw [if_neg (show j+1 ≠ 7 by omega)]
    exact (same he.1 hy).trans (by norm_num)
  have ht := (Laurel.shift_ok hp hy p).approx
  rw [Hazel.adjust,Hazel.adjust,← mul_sub,norm_mul,norm_mul,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hpos]
  exact (mul_le_mul (mul_le_mul hx' ht (norm_nonneg _) (by norm_num))
    (same he.2 hy) (norm_nonneg _) (by norm_num)).trans (by norm_num)

end
end VortexM2.Sequoia
