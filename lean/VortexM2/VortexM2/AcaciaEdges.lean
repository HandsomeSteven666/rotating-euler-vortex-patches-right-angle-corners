import VortexM2.AcaciaTests
import VortexM2.CatalpaJoint
import VortexM2.AcaciaModels

open Filter Set
namespace VortexM2.Acacia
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
open Aucuba (packet val_d)
open Laurel (band)

open Sorbus (window site)
open Catalpa (weight_cap)

theorem initial_weight (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    ‖Ash.weight m 0 F (site y) start p‖ ≤ (start*(8/5)+33/20)*(start*(8/5)) := by
  have hd := window hy
  have hs : Acer.tiny (site y*start) :=
    ⟨mul_pos hd.1 (by norm_num [start]),(mul_le_mul_of_nonneg_right hd.2
      (by norm_num [start] : 0 ≤ start)).trans (by norm_num [start])⟩
  have hb : ‖major m 0 F (site y) start‖ ≤ start*(8/5) := by
    rw [major,Ash.foot,if_pos rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by norm_num [start] : 0 < start)]
    exact mul_le_mul_of_nonneg_left (Acer.short hp hs) (by norm_num [start])
  simp only [Ash.weight,Maple.scale,if_true,Complex.ofReal_one,one_mul,norm_mul]
  have ha := (norm_add_le _ _).trans (add_le_add hb (turn_bound hp hy p))
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem half_weight (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    ‖Ash.weight m 0 F (site y) (1/2) p‖ ≤ 2 := by
  have hb : ‖major m 0 F (site y) (1/2)‖ ≤ 4/5 := by
    rw [major,Ash.foot,if_pos rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [low_norm hp hy]
  simp only [Ash.weight,Maple.scale,if_true,Complex.ofReal_one,one_mul,norm_mul]
  have ha := (norm_add_le _ _).trans (add_le_add hb (turn_bound hp hy p))
  exact (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)).trans (by norm_num)

theorem tight (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 7) (p : Bool)
    (hx : x ∈ Icc (cut j) (cut (j+1))) : ‖(Oak.packet (packet m j y) 0 p).p x‖ ≤ 4 := by
  have hu : j < 8 := by omega
  simp only [Oak.packet,Oak.retime,packet,Ginkgo.witness,Function.comp_apply,Laurel.scale,
    if_neg (show j ≠ 7 by omega)]
  exact val_d hp.order hu p (inside hu hx) hy

theorem edge (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Elm.edge m F (Oak.packet (packet m 0 y)) (Sorbus.site y) start (12*start) := by
  intro p
  have ha : start ∈ Icc (cut 0) (cut (0+1)) := ⟨le_rfl,(ranges (by decide : 0 < 8)).2.1⟩
  have hh := tight hp hy (by decide : 0 < 7) p ha
  have hw := initial_weight hp hy p
  rw [norm_mul]
  exact (mul_le_mul hw hh (norm_nonneg _) (by norm_num [Lime.start])).trans
    (by norm_num [Lime.start])

theorem charge (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Fir.charge m F (Sorbus.site y) (packet m 3 y) (packet m 4 y) := by
  intro p
  have hx : 1/2 ∈ Icc (cut 3) (cut (3+1)) := ⟨(ranges (by decide : 3 < 8)).2.1,le_rfl⟩
  have hl := tight hp hy (by decide : 3 < 7) p hx
  have hr := tight hp hy (by decide : 4 < 7) p
    (show 1/2 ∈ Icc (cut 4) (cut (4+1)) from ⟨le_rfl,(ranges (by decide : 4 < 8)).2.1⟩)
  have hw := half_weight hp hy p
  rw [Ash.cost,norm_mul]
  exact (mul_le_mul hw ((norm_sub_le _ _).trans (add_le_add hl hr))
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem top_edge (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Elm.edge m F (Oak.packet (packet m 7 y)) (Sorbus.site y) 96 (2^36) := by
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
  have hh := Aucuba.val_h hp.order (by decide : 0 < 8) p hx hy
  have ht := (Tamarix.shift_ok hp hy p).approx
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
end VortexM2.Acacia
