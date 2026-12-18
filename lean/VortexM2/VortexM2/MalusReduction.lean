import VortexM2.MalusDiscard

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


def upper (m : ℕ) (F : ℝ → ℝ) (y : ℝ) :=
  Oak.value m F (packet m 6 y) (site y) (Real.exp 2)
def jump (m : ℕ) (F : ℝ → ℝ) (y : ℝ) :=
  Oak.value m F (packet m 3 y) (site y) (1/2)-
    Oak.value m F (packet m 4 y) (site y) (1/2)

theorem track (hp : Profile m F M) (hd : window (site y)) (hy : y ∈ Icc (-1:ℝ) 1) :
    Track (main m F (site y)) start (Real.exp 2) (upper m F y+jump m F y) (25/10^14) := by
  have he := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 96)).mp Graded.ninety_six.1
  have ha : (1:ℝ)/2 ≤ Real.exp 2 :=
    (by norm_num : (1:ℝ)/2 ≤ 1).trans (Real.one_le_exp (by norm_num))
  have h := Oak.split_join (by norm_num [start] : start ≤ 1/2) ha
    (lower hp hd hy) (right_path hp hd hy)
  have hh : Oak.loss start (Real.exp 2) Oak.tolerance ≤ 12/10^14 := by
    refine le_trans ?_ Oak.total
    unfold Oak.loss
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.log_le_log (Real.exp_pos _) he) _)
      (by norm_num [Oak.tolerance])
  unfold Oak.Chain at h
  apply h.round
  rw [zero_add,zero_add,upper,jump,add_sub_add_right_eq_sub,sub_right_comm,sub_self,zero_sub,abs_neg]
  linarith only [discard hp hd hy,Oak.combine start (1/2) (Real.exp 2) Oak.tolerance,hh]

def near (m : ℕ) (F : ℝ → ℝ) (i : ℕ) (y : ℝ) :=
  upper m F (Myrica.axis i y)+jump m F (Myrica.axis i y)

theorem short (hp : Profile m F M) (hi : i ∈ Icc 3 5) (hy : y ∈ Icc (-1:ℝ) 1) :
    Track (main m F (Limit.angle (place i y))) start (Real.exp 2) (near m F i y) (25/10^14) := by
  rw [← Myrica.at_axis,near]
  exact track hp (by rw [Myrica.at_axis];exact Cotinus.later hi.1 hy) (Myrica.fits_axis hi hy)

theorem reduction (hp : Profile m F M) (hi : i ∈ Icc 3 5) (hy : y ∈ Icc (-1:ℝ) 1) :
    let d := Limit.angle (place i y)
    ∃ j < 6, ∃ k ∈ Icc 4 5, Laburnum.range j d 96 ∧ Laburnum.range k d (Real.exp 2) ∧
      Track (ray m F d) start (ceiling d) (near m F i y+Genista.correction m F d j k)
        (2553/10^16) := by
  rw [show (2553:ℝ)/10^16 = 25/10^14+53/10^16 by norm_num]
  exact Genista.middle hp hi hy (short hp hi hy)

end
end VortexM2.Malus
