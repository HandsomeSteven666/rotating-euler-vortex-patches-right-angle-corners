import VortexM2.CatalpaPaths
import VortexM2.SequoiaEnds

open Filter Set
namespace VortexM2.Catalpa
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

open Sequoia (cut starts walls inside ranges ends)
open Magnolia (packet val_d)
open Laurel (band)

theorem direction (hp : Profile m F M) (hd : narrow d) : ‖Maple.vector m F d‖ ≤ 3/2 := by
  have hh : ‖Aspen.linear 1‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num [Aspen.linear]
  have ht : ‖Aspen.linear 1‖ ≤ 17/12 := by nlinarith only [hh]
  exact (Willow.norm_le_norm_sub_add _ _).trans
    ((add_le_add (vector hp hd) ht).trans (by norm_num))

theorem near_weight (hp : Profile m F M) (hd : narrow d) (hx : x ∈ Ioc (0:ℝ) 1) (p : Bool) :
    ‖Ash.weight m 0 F d x p‖ ≤ (x*(3/2)+3/2)*(x*(3/2)) := by
  have hs : narrow (d*x) :=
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


theorem weight_cap (hp : Profile m F M) (hd : Full d) (hx : x ∈ Icc start 96) (p : Bool)
    (hb : x ≤ b) : ‖Ash.weight m 0 F d x p‖ ≤ (b*6+6)*(b*6) := by
  have hn := (by norm_num [Lime.start] : 0 < start).trans_le hx.1
  have hs : d*x ∈ Ioc 0 Real.pi :=
    ⟨mul_pos hd.phase.1 hn,(mul_le_mul_of_nonneg_left hx.2 hd.phase.1.le).trans
      (by rw [mul_comm];exact hd.upper)⟩
  have ha : ‖major m 0 F d x‖ ≤ b*6 := by
    rw [major,Ash.foot,if_pos rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
    exact mul_le_mul hb (Maple.vector_size hp.order.1 hp.graph.frame hs)
      (norm_nonneg _) (hn.le.trans hb)
  have ht : ‖shift m F d p‖ ≤ 6 := by
    rw [shift,norm_neg,Maple.pick_norm]
    exact Maple.vector_size hp.order.1 hp.graph.frame hd.phase
  simp only [Ash.weight,Maple.scale,if_true,Complex.ofReal_one,one_mul,norm_mul]
  exact mul_le_mul ((norm_add_le _ _).trans (add_le_add ha ht)) ha (norm_nonneg _)
    ((norm_nonneg _).trans ((norm_add_le _ _).trans (add_le_add ha ht)))

theorem tight (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 7) (p : Bool)
    (hx : x ∈ Icc (cut j) (cut (j+1))) : ‖(Oak.packet (packet m j y) 0 p).p x‖ ≤ 4 := by
  have hu : j < 8 := by omega
  simp only [Oak.packet,Oak.retime,packet,Ginkgo.witness,Function.comp_apply,Laurel.scale,
    if_neg (show j ≠ 7 by omega)]
  exact val_d hp.order hu p (inside hu hx) hy

theorem edge (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Elm.edge m F (Oak.packet (packet m 0 y)) (Cassis.phase y) start (12*start) := by
  intro p
  have ha : start ∈ Icc (cut 0) (cut (0+1)) := ⟨le_rfl,(ranges (by decide : 0 < 8)).2.1⟩
  have hh := tight hp hy (by decide : 0 < 7) p ha
  have hw := near_weight hp (window hy) (show start ∈ Ioc (0:ℝ) 1 by norm_num [Lime.start]) p
  rw [norm_mul]
  exact (mul_le_mul hw hh (norm_nonneg _) (by norm_num [Lime.start])).trans
    (by norm_num [Lime.start])

theorem charge (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Fir.charge m F (Cassis.phase y) (packet m 3 y) (packet m 4 y) := by
  intro p
  have hx : 1/2 ∈ Icc (cut 3) (cut (3+1)) := ⟨(ranges (by decide : 3 < 8)).2.1,le_rfl⟩
  have hl := tight hp hy (by decide : 3 < 7) p hx
  have hr := tight hp hy (by decide : 4 < 7) p
    (show 1/2 ∈ Icc (cut 4) (cut (4+1)) from ⟨le_rfl,(ranges (by decide : 4 < 8)).2.1⟩)
  have hw := near_weight hp (window hy) (show (1:ℝ)/2 ∈ Ioc (0:ℝ) 1 by norm_num) p
  rw [Ash.cost,norm_mul]
  exact (mul_le_mul hw ((norm_sub_le _ _).trans (add_le_add hl hr))
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem top (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Elm.edge m F (Oak.packet (packet m 7 y)) (Cassis.phase y) 96 (2^36) := by
  have ht := inside (by decide : 7 < 8)
    (show 96 ∈ Icc (cut 7) (cut (7+1)) from ⟨(ranges (by decide : 7 < 8)).2.1,le_rfl⟩)
  intro p
  have hh := val_d hp.order (by decide : 7 < 8) p ht hy
  have hb := weight_cap hp (window hy).full
    (by norm_num [Lime.start] : (96:ℝ) ∈ Icc start 96) p (le_refl _)
  have hv : ‖(Oak.packet (packet m 7 y) 0 p).p 96‖ ≤ 4/96 := by
    simp only [Oak.packet,Oak.retime,packet,Ginkgo.witness,Function.comp_apply,Laurel.scale,
      if_true,Laurel.point,Flax.step,Ginkgo.inverse,Real.exp_log (by norm_num : (0:ℝ)<96),
      norm_div,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num : (0:ℝ)<96)]
    exact div_le_div_of_nonneg_right hh (by norm_num)
  rw [norm_mul]
  exact (mul_le_mul hb hv (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem start_bound (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) (d : ℝ) :
    ‖Ash.flux m 0 d start ((Oak.packet (packet m 0 y) 0 p).q start)‖ ≤
      18*start := by
  have hs : 0 < start := by norm_num [Lime.start]
  have hx := inside (show 0 < 8 by decide)
    (show start ∈ Icc (cut 0) (cut (0+1)) from ⟨le_rfl,(ranges (by decide : 0 < 8)).2.1⟩)
  have hh := Magnolia.val_h hp.order (by decide : 0 < 8) p hx hy
  have ht := (Cassis.shift_ok hp hy p).approx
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

end
end VortexM2.Catalpa
