import VortexM2.ReedAdjacent

open Filter Set
namespace VortexM2.Reed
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

open Flax (band)
theorem direction (hp : Profile m F M) (hd : late d) : ‖Maple.vector m F d‖ ≤ 3/2 := by
  have hh : ‖Aspen.linear 1‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num [Aspen.linear]
  have ht : ‖Aspen.linear 1‖ ≤ 17/12 := by nlinarith only [hh]
  exact (Willow.norm_le_norm_sub_add _ _).trans
    ((add_le_add (Fir.vector hp hd) ht).trans (by norm_num))

theorem weight (hp : Profile m F M) (hd : late d) (hx : x ∈ Ioc (0:ℝ) 1) (p : Bool) :
    ‖Ash.weight m 0 F d x p‖ ≤ (x*(3/2)+3/2)*(x*(3/2)) := by
  have hs : late (d*x) :=
    ⟨mul_pos hd.1 hx.1,(mul_le_of_le_one_right hd.1.le hx.2).trans hd.2⟩
  have hb : ‖major m 0 F d x‖ ≤ x*(3/2) := by
    rw [major,Ash.foot,if_pos rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
    exact mul_le_mul_of_nonneg_left (direction hp hs) hx.1.le
  have ht : ‖shift m F d p‖ ≤ 3/2 := by
    rw [shift,norm_neg,Maple.pick_norm]
    exact direction hp hd
  simp only [Ash.weight,Maple.scale,if_true,Complex.ofReal_one,one_mul,norm_mul]
  exact mul_le_mul ((norm_add_le _ _).trans (add_le_add hb ht)) hb (norm_nonneg _)
    ((norm_nonneg _).trans ((norm_add_le _ _).trans (add_le_add hb ht)))

theorem small_weight (hp : Profile m F M) (hd : late d) (hx : x ∈ Icc start 1) (p : Bool) :
    ‖Ash.weight m 0 F d x p‖ ≤ 5 := by
  have hn : 0 < x := lt_of_lt_of_le (by norm_num [Lime.start]) hx.1
  have hh := mul_le_mul_of_nonneg_right hx.2 (by norm_num : (0:ℝ) ≤ 3/2)
  exact (weight hp hd ⟨hn,hx.2⟩ p).trans
    ((mul_le_mul (add_le_add hh le_rfl) hh (by positivity) (by norm_num)).trans (by norm_num))

theorem join_bound (hp : Profile m F M) (hd : late d) (hx : x ∈ Icc start (1:ℝ)) (u v : Packet)
    (hh : ∀ p, ‖(Oak.packet u 0 p).p x-(Oak.packet v 0 p).p x‖ ≤ 1/2^79 ∧
      ‖(Oak.packet u 0 p).q x-(Oak.packet v 0 p).q x‖ ≤ 1/2^77) :
    |Oak.value m F u d x-Oak.value m F v d x| ≤ 1/2^60 := by
  have he (p : Bool) : Ash.cost m 0 F d x p (Oak.packet u 0 p) (Oak.packet v 0 p) ≤
      5*(1/2^79) := by
    rw [Ash.cost,norm_mul]
    exact mul_le_mul (small_weight hp hd hx p) (hh p).1 (norm_nonneg _) (by norm_num)
  have hm := Elm.seam hp hd (show x ∈ Icc start 96 from
    ⟨hx.1,hx.2.trans (by norm_num)⟩) he
  have ht : |Ash.term m 0 d x (Oak.packet u) (Oak.packet v)| ≤ 2*(1/2^77) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [Ash.flux,norm_mul,norm_pow,Ash.direction_norm,one_pow,one_mul,two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hh false).2 (hh true).2)
  unfold Oak.value
  rw [abs_le] at hm ht ⊢
  constructor <;> linarith only [hm.1,hm.2,ht.1,ht.2]

theorem seam (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 3)
    (ha : start ≤ Real.exp (Flax.hi (band j))) :
    let d := Hazel.phase y
    let x := Real.exp (Flax.hi (band j))
    |Oak.value m F (packet m j y) d x-Oak.value m F (packet m (j+1) y) d x| ≤ 1/2^60 :=
  join_bound hp (Elm.later (by decide : 8 ≤ 9) hy)
    ⟨ha,one (by omega : j < 4)⟩ _ _ (boundary hp hy hj)

end
end VortexM2.Reed
