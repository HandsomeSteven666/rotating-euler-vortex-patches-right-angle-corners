import VortexM2.MalusPaths

open Filter Set
namespace VortexM2.Malus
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

open Myrica (site)
open Cotinus (window)
open Sequoia (cut starts walls inside ranges ends)
open Ligustrum (packet data)
open Laurel (band)

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false


theorem narrow (hm : m ∈ Icc 2 3) (p : Bool) :
    Ginkgo.enough (Ginkgo.packed 0 (data m 0 p).d) 2 = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> cases p <;> decide +kernel

theorem first (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    let w := Oak.packet (packet m 0 y) 0 p
    ‖w.p start‖ ≤ 2 ∧ ‖w.q start‖ ≤ 18*start := by
  have ha : start ∈ Icc (cut 0) (cut (0+1)) := ⟨le_rfl,(ranges (by decide : 0 < 8)).2.1⟩
  have hx := inside (by decide : 0 < 8) ha
  have hh := Ginkgo.norm (Ginkgo.packed_ok 0 _) (narrow hp.order p) hx hy
  have hq := Ligustrum.val_h hp.order (show 0 < 7 by decide) p hx hy
  have ht := (Myrica.shift_ok hp hy p).approx
  have hs : 0 < start := by norm_num [Lime.start]
  simp only [Oak.packet,Oak.retime,packet,Ginkgo.witness,Function.comp_apply,Laurel.scale,
    if_neg (show ¬ (0:ℕ) = 7 by decide),Real.exp_log hs]
  constructor
  · exact hh.trans (by norm_num)
  rw [Hazel.adjust,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ht hs.le) hq (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem weight (hp : Profile m F M) (hd : window (site y)) (hy : y ∈ Icc (-1:ℝ) 1)
    (p : Bool) :
    ‖Ash.weight m 0 F (site y) start p‖ ≤ (start*(8/5)+2)*(start*(8/5)) := by
  have hs : Acer.tiny (site y*start) :=
    ⟨mul_pos hd.1 (by norm_num [start]),(mul_le_mul_of_nonneg_right hd.2
      (by norm_num [start] : 0 ≤ start)).trans (by unfold Lime.start;linarith only [Real.pi_lt_four])⟩
  have hb : ‖major m 0 F (site y) start‖ ≤ start*(8/5) := by
    rw [major,Ash.foot,if_pos rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by norm_num [start] : 0 < start)]
    exact mul_le_mul_of_nonneg_left (Acer.short hp hs) (by norm_num [start])
  have ht : ‖shift m F (site y) p‖ ≤ 2 := by
    have he : Wisteria.Band (site y) 96 := ⟨hd,by
        rw [site,Sap.time,Grove.angle,Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne',
          Real.log_exp]
        linarith only [(Myrica.outer_mem hy).2],
      (Real.le_log_iff_exp_le (by norm_num)).mp Graded.ninety_six.1,le_rfl⟩
    exact he.move hp p
  simp only [Ash.weight,Maple.scale,if_true,Complex.ofReal_one,one_mul,norm_mul]
  have ha := (norm_add_le _ _).trans (add_le_add hb ht)
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

end
end VortexM2.Malus
