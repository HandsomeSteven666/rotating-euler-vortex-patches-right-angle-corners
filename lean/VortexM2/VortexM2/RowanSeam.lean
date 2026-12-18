import VortexM2.RowanJoint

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
theorem weight (hp : Profile m F M) (hd : late d) (hx : x ∈ Icc (1:ℝ) 8) (p : Bool) :
    ‖Ash.weight m 0 F d x p‖ ≤ 2592 := by
  have hn := zero_lt_one.trans_le hx.1
  have hs : d*x ∈ Ioc 0 Real.pi :=
    ⟨mul_pos hd.1 hn,(mul_le_mul hd.2 hx.2 hn.le (by norm_num)).trans
      (by linarith only [Real.pi_gt_three])⟩
  have hb : ‖major m 0 F d x‖ ≤ 48 := by
    rw [major,Ash.foot,if_pos rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
    exact (mul_le_mul hx.2 (Maple.vector_size hp.order.1 hp.graph.frame hs)
      (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have ht : ‖shift m F d p‖ ≤ 6 := by
    rw [shift,norm_neg,Maple.pick_norm]
    exact Maple.vector_size hp.order.1 hp.graph.frame hd.phase
  simp only [Ash.weight,Maple.scale,if_true,Complex.ofReal_one,one_mul,norm_mul]
  exact (mul_le_mul ((norm_add_le _ _).trans (add_le_add hb ht)) hb (norm_nonneg _)
    (by norm_num)).trans (by norm_num)

theorem join_bound (hp : Profile m F M) (hd : late d) (hx : x ∈ Icc (1:ℝ) 8) (u v : Packet)
    (hh : ∀ p, ‖(Oak.packet u 0 p).p x-(Oak.packet v 0 p).p x‖ ≤ 1/2^83 ∧
      ‖(Oak.packet u 0 p).q x-(Oak.packet v 0 p).q x‖ ≤ 1/2^78) :
    |Oak.value m F u d x-Oak.value m F v d x| ≤ 1/2^55 := by
  have he (p : Bool) : Ash.cost m 0 F d x p (Oak.packet u 0 p) (Oak.packet v 0 p) ≤
      2592*(1/2^83) := by
    rw [Ash.cost,norm_mul]
    exact mul_le_mul (weight hp hd hx p) (hh p).1 (norm_nonneg _) (by norm_num)
  have hm := Elm.seam hp hd (show x ∈ Icc start 96 from
    ⟨(by norm_num [Lime.start] : start ≤ 1).trans hx.1,hx.2.trans (by norm_num)⟩) he
  have ht : |Ash.term m 0 d x (Oak.packet u) (Oak.packet v)| ≤ 2*(1/2^78) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [Ash.flux,norm_mul,norm_pow,Ash.direction_norm,one_pow,one_mul,two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hh false).2 (hh true).2)
  unfold Oak.value
  rw [abs_le] at hm ht ⊢
  constructor <;> linarith only [hm.1,hm.2,ht.1,ht.2]

theorem seam (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    let d := Hazel.phase y
    |Oak.value m F (Larch.packet m true y) d (Real.exp 2)-
      Oak.value m F (packet m y) d (Real.exp 2)| ≤ 1/2^55 :=
  join_bound hp (Elm.later (by decide : 8 ≤ 9) hy)
    ⟨Real.one_le_exp_iff.mpr (by norm_num),Larch.exp_bound⟩ _ _ (boundary hp hy)

end
end VortexM2.Rowan
