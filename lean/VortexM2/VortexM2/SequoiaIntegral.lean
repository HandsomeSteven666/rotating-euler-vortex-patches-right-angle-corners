import VortexM2.SequoiaEnds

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
theorem start_bound (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) (d : ℝ) :
    ‖Ash.flux m 0 d start ((Oak.packet (packet m 0 y) 0 p).q start)‖ ≤
      18*start := by
  have hs : 0 < start := by norm_num [Lime.start]
  have hx := inside (show 0 < 8 by decide)
    (show start ∈ Icc (cut 0) (cut (0+1)) from ⟨le_rfl,(ranges (by decide : 0 < 8)).2.1⟩)
  have hh := Ginkgo.val_h hp.order (by decide : 0 < 8) p hx hy
  have ht := (Laurel.shift_ok hp hy p).approx
  rw [Ash.flux,norm_mul,norm_pow,Ash.direction_norm,one_pow,one_mul]
  simp only [Oak.packet,Oak.retime,packet,Ginkgo.witness,Function.comp_apply,Hazel.adjust,
    Real.exp_log hs,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ht hs.le) hh (norm_nonneg _) (by positivity)).trans
    (by norm_num [Lime.start])

theorem bottom (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (d : ℝ) :
    |Elm.bottom m (Oak.packet (packet m 0 y)) d| ≤ 1/10^15 := by
  rw [Elm.bottom]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans
    ((add_le_add (start_bound hp hy false d) (start_bound hp hy true d)).trans
      (by norm_num [Lime.start])))

def result (m : ℕ) (F : ℝ → ℝ) (y : ℝ) :=
  Fir.output m F (Laurel.phase y) (packet m 0 y) (packet m 3 y)
    (packet m 4 y) (packet m 7 y) 0 0

theorem finish (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hc : |result m F y-t| ≤ 18/10^14) :
    Track (main m F (Laurel.phase y)) start 96 t (55/10^14) := by
  apply Fir.finish hp (late8 hy) (lower hp hy) (upper hp hy)
    (edge hp hy) (top hp hy) (charge hp hy)
  unfold result at hc
  linarith only [hc]

theorem track (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Track (main m F (Laurel.phase y)) start 96 (result m F y) (55/10^14) :=
  finish hp hy (by rw [sub_self,abs_zero];norm_num)

theorem integral (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Graded.actual m F 8 y-result m F y| ≤ 91/10^14 := by
  have hd := late8 hy
  have he := Elm.transfer hp hd (track hp hy)
  have ht := Track.join Lime.begins (Lime.before hd.phase) (Lime.first_interval hp hd.phase) he
  rw [zero_add] at ht
  have hh := ht.sound (Clover.integrable hp.order.1 hp.graph.frame hd.phase)
  have hl := Clover.strip_error hp.order hp.graph.frame hd.phase
  rw [Clover.strip] at hl
  rw [Graded.actual,← Laurel.phase_eq]
  exact (abs_sub_le _ _ _).trans ((add_le_add hl hh).trans (by norm_num))

end
end VortexM2.Sequoia
