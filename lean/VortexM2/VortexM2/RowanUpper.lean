import VortexM2.RowanSeam

open Filter Set
namespace VortexM2.Rowan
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

open Willow (shiftAt angle_close shift_close small Close close same norm_slope norm_vector)
theorem weight96 (hp : Profile m F M) (hd : late d) (hx : x ∈ Icc (1:ℝ) 96) (p : Bool) :
    ‖Ash.weight m 0 F d x p‖ ≤ 335232 := by
  have hn := zero_lt_one.trans_le hx.1
  have hs : d*x ∈ Ioc 0 Real.pi :=
    ⟨mul_pos hd.1 hn,(mul_le_mul hd.2 hx.2 hn.le (by norm_num)).trans
      (by linarith only [Real.pi_gt_three])⟩
  have hb : ‖major m 0 F d x‖ ≤ 576 := by
    rw [major,Ash.foot,if_pos rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
    exact (mul_le_mul hx.2 (Maple.vector_size hp.order.1 hp.graph.frame hs)
      (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have ht : ‖shift m F d p‖ ≤ 6 := by
    rw [shift,norm_neg,Maple.pick_norm]
    exact Maple.vector_size hp.order.1 hp.graph.frame hd.phase
  simp only [Ash.weight,Maple.scale,if_true,Complex.ofReal_one,one_mul,norm_mul]
  exact (mul_le_mul ((norm_add_le _ _).trans (add_le_add hb ht)) hb (norm_nonneg _)
    (by norm_num)).trans (by norm_num)


def error : ℝ := 1/2^60+1/2^55

theorem upper (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Oak.Chain m F (Hazel.phase y) (1/2) 96 (Larch.packet m false y) (packet m y) 0
      (Oak.loss (1/2) 96 Oak.tolerance+error) := by
  have ha : 1/2 ≤ Real.exp 2 :=
    le_trans (by norm_num : (1:ℝ)/2 ≤ 1) (Real.one_le_exp_iff.mpr (by norm_num))
  have hh := Oak.join ha (Larch.exp_bound.trans (by norm_num : (8:ℝ) ≤ 96))
    (Larch.chain hp hy) (chain hp hy) (y:=0) (η:=1/2^55)
    (by rw [sub_zero];exact seam hp hy)
  simp only [add_zero,Larch.allowance] at hh
  rw [show ∀ a b : ℝ, a+1/2^60+b+1/2^55 = a+b+error by intros;unfold error;ring,
    Oak.combine] at hh
  exact hh

theorem edge (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Elm.edge m F (Oak.packet (packet m y)) (Hazel.phase y) 96 (2^36) := by
  have hl : Real.log 96 ≤ 37/8 := Calyx.log96.2.trans (by norm_num [Calyx.l96])
  have ht := inside ⟨Graded.ninety_six.1,hl⟩
  intro p
  have hh := (Hazel.norm (passed hp.order p).d ht hy).1
  have hb := weight96 hp (show late (Hazel.phase y) from Elm.later (by decide : 8 ≤ 9) hy)
    (by norm_num : (96:ℝ) ∈ Icc (1:ℝ) 96) p
  have hv : ‖(Oak.packet (packet m y) 0 p).p 96‖ ≤ 4/96 := by
    simp only [Oak.packet,Oak.retime,packet,witness,Function.comp_apply,Real.exp_log
      (by norm_num : (0:ℝ)<96),norm_div,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num : (0:ℝ)<96)]
    exact div_le_div_of_nonneg_right hh (by norm_num)
  rw [norm_mul]
  exact (mul_le_mul hb hv (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem finish {v l : Packet} {ε : ℝ} (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hl : Oak.Chain m F (Hazel.phase y) start (1/2) v l s (Oak.loss start (1/2) Oak.tolerance+ε))
    (ha : Elm.edge m F (Oak.packet v) (Hazel.phase y) start (12*start))
    (hc : Fir.charge m F (Hazel.phase y) l (Larch.packet m false y))
    (he : ε+error+|Fir.output m F (Hazel.phase y) v l (Larch.packet m false y)
      (packet m y) s 0-table m 9 y| ≤ 19/10^14) :
    Track (main m F (Hazel.phase y)) start 96 (table m 9 y) (55/10^14) :=
  Fir.finish hp (Elm.later (by decide : 8 ≤ 9) hy) hl (upper hp hy) ha (edge hp hy) hc he

end
end VortexM2.Rowan
