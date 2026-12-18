import VortexM2.SequoiaChain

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

theorem inside (hj : j < 8) (hx : x ∈ Icc (cut j) (cut (j+1))) :
    Flax.coord (band j) (Real.log x) ∈ Icc (-1:ℝ) 1 := by
  have h := ranges hj
  have hn := (Real.exp_pos _).trans_le (h.1.trans hx.1)
  have hv := (Real.le_log_iff_exp_le hn).mpr (h.1.trans hx.1)
  have ht := (Real.log_le_iff_le_exp hn).mpr (hx.2.trans h.2.2)
  exact Ginkgo.inside j ⟨hv,ht⟩

theorem tight (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 7) (p : Bool)
    (hx : x ∈ Icc (cut j) (cut (j+1))) : ‖(Oak.packet (packet m j y) 0 p).p x‖ ≤ 4 := by
  have hu : j < 8 := by omega
  simp only [Oak.packet,Oak.retime,packet,Ginkgo.witness,Function.comp_apply,Laurel.scale,
    if_neg (show j ≠ 7 by omega)]
  exact Ginkgo.val_d hp.order hu p (inside hu hx) hy

theorem edge (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Elm.edge m F (Oak.packet (packet m 0 y)) (Laurel.phase y) start (12*start) := by
  intro p
  have ha : start ∈ Icc (cut 0) (cut (0+1)) := ⟨le_rfl,(ranges (by decide : 0 < 8)).2.1⟩
  have hh := tight hp hy (by decide : 0 < 7) p ha
  have hw := Reed.weight hp (late8 hy) (show start ∈ Ioc (0:ℝ) 1 by norm_num [Lime.start]) p
  rw [norm_mul]
  exact (mul_le_mul hw hh (norm_nonneg _) (by norm_num [Lime.start])).trans
    (by norm_num [Lime.start])

theorem charge (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Fir.charge m F (Laurel.phase y) (packet m 3 y) (packet m 4 y) := by
  intro p
  have hx : 1/2 ∈ Icc (cut 3) (cut (3+1)) := ⟨(ranges (by decide : 3 < 8)).2.1,le_rfl⟩
  have hl := tight hp hy (by decide : 3 < 7) p hx
  have hr := tight hp hy (by decide : 4 < 7) p
    (show 1/2 ∈ Icc (cut 4) (cut (4+1)) from ⟨le_rfl,(ranges (by decide : 4 < 8)).2.1⟩)
  have hw := Reed.weight hp (late8 hy) (show (1:ℝ)/2 ∈ Ioc (0:ℝ) 1 by norm_num) p
  rw [Ash.cost,norm_mul]
  exact (mul_le_mul hw ((norm_sub_le _ _).trans (add_le_add hl hr))
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem top (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Elm.edge m F (Oak.packet (packet m 7 y)) (Laurel.phase y) 96 (2^36) := by
  have ht := inside (by decide : 7 < 8)
    (show 96 ∈ Icc (cut 7) (cut (7+1)) from ⟨(ranges (by decide : 7 < 8)).2.1,le_rfl⟩)
  intro p
  have hh := Ginkgo.val_d hp.order (by decide : 7 < 8) p ht hy
  have hb := Rowan.weight96 hp (late8 hy) (by norm_num : (96:ℝ) ∈ Icc (1:ℝ) 96) p
  have hv : ‖(Oak.packet (packet m 7 y) 0 p).p 96‖ ≤ 4/96 := by
    simp only [Oak.packet,Oak.retime,packet,Ginkgo.witness,Function.comp_apply,Laurel.scale,
      if_true,Laurel.point,Flax.step,Ginkgo.inverse,Real.exp_log (by norm_num : (0:ℝ)<96),
      norm_div,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num : (0:ℝ)<96)]
    exact div_le_div_of_nonneg_right hh (by norm_num)
  rw [norm_mul]
  exact (mul_le_mul hb hv (norm_nonneg _) (by norm_num)).trans (by norm_num)

end
end VortexM2.Sequoia
