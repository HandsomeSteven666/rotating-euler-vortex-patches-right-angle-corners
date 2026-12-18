import VortexM2.ReedChain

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
theorem tight_at (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 4) (p : Bool)
    (ht : tight (data m j p).d = true) (hx : x ∈ Icc (cut j) (cut (j+1))) :
    ‖(Oak.packet (packet m j y) 0 p).p x‖ ≤ 4 := by
  have h := ranges hj
  have hn := (Real.exp_pos _).trans_le (h.1.trans hx.1)
  have hv := (Real.le_log_iff_exp_le hn).mpr (h.1.trans hx.1)
  have hu := (Real.log_le_iff_le_exp hn).mpr (hx.2.trans h.2.2)
  exact tight_ok (passed hp.order hj p).d ht ((Flax.verified hj).1.inside ⟨hv,hu⟩) hy

theorem edge (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Elm.edge m F (Oak.packet (packet m 0 y)) (Hazel.phase y) start (12*start) := by
  intro p
  have ha : start ∈ Icc (cut 0) (cut (0+1)) := ⟨le_rfl,(ranges (by decide : 0 < 4)).2.1⟩
  have hh := tight_at hp hy (by decide : 0 < 4) p (tight_0 hp.order p) ha
  have hd : late (Hazel.phase y) := Elm.later (by decide : 8 ≤ 9) hy
  have hw := weight hp hd (show start ∈ Ioc (0:ℝ) 1 by norm_num [Lime.start]) p
  rw [norm_mul]
  exact (mul_le_mul hw hh (norm_nonneg _) (by norm_num [Lime.start])).trans
    (by norm_num [Lime.start])

theorem charge (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Fir.charge m F (Hazel.phase y) (packet m 3 y) (Larch.packet m false y) := by
  intro p
  have hx : 1/2 ∈ Icc (cut 3) (cut (3+1)) := ⟨(ranges (by decide : 3 < 4)).2.1,le_rfl⟩
  have hl := tight_at hp hy (by decide : 3 < 4) p (tight_3 hp.order p) hx
  have hu : Larch.param false (Real.log (1/2)) ∈ Icc (-1:ℝ) 1 := by
    rw [half_log]
    norm_num [Larch.param,Larch.base,Hazel.coord]
    constructor <;> linarith only [Real.log_two_gt_d9,Real.log_two_lt_d9]
  have hr : ‖(Oak.packet (Larch.packet m false y) 0 p).p (1/2)‖ ≤ 4 :=
    (Hazel.norm (Larch.passed hp.order false p).d hu hy).1
  have hd : late (Hazel.phase y) := Elm.later (by decide : 8 ≤ 9) hy
  have hw := weight hp hd (show (1:ℝ)/2 ∈ Ioc (0:ℝ) 1 by norm_num) p
  rw [Ash.cost,norm_mul]
  exact (mul_le_mul hw ((norm_sub_le _ _).trans (add_le_add hl hr))
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

def result (m : ℕ) (F : ℝ → ℝ) (y : ℝ) :=
  Fir.output m F (Hazel.phase y) (packet m 0 y) (packet m 3 y)
    (Larch.packet m false y) (Rowan.packet m y) 0 0

def Match (m : ℕ) (F : ℝ → ℝ) :=
  ∀ y ∈ Icc (-1:ℝ) 1, |result m F y-table m 9 y| ≤ 18/10^14

theorem finish (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hc : |result m F y-table m 9 y| ≤ 18/10^14) :
    Track (main m F (Hazel.phase y)) start 96 (table m 9 y) (55/10^14) := by
  apply Rowan.finish hp hy (lower hp hy) (edge hp hy) (charge hp hy)
  rw [Rowan.error]
  unfold result at hc
  linarith only [hc]

end
end VortexM2.Reed
