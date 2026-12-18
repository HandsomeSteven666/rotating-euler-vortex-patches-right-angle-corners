import VortexM2.FirRay

open Filter Set
namespace VortexM2.Fir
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

def origin : ℂ := Aspen.linear 1/2

def target (p : Bool) := origin-Maple.pick p (Aspen.linear 1)

structure Near (A U : ℂ) : Prop where
  close : ‖A-U‖ ≤ 1/8
  high : 1/2 ≤ |U.im|
  size : ‖U‖ ≤ 2

theorem lower_half (hp : Profile m F M) (hd : late d) :
    ‖major m 0 F d (1/2)-origin‖ ≤ 1/24 := by
  have hs : late (d*(1/2)) :=
    ⟨mul_pos hd.1 (by norm_num),by linarith only [hd.1,hd.2]⟩
  rw [major,Ash.foot,if_pos rfl,origin,show Aspen.linear 1/2 =
      (↑(1/2:ℝ):ℂ)*Aspen.linear 1 by push_cast;ring,
    ← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num :
      (0:ℝ) < 1/2)]
  linarith only [vector hp hs]

theorem base_near (hp : Profile m F M) (hd : late d) :
    Near (major m 0 F d (1/2)) origin := by
  refine ⟨(lower_half hp hd).trans (by norm_num),?_,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  all_goals norm_num [origin,Aspen.linear,Complex.div_ofNat_im,Complex.div_ofNat_re,abs_div]

theorem shifted_near (hp : Profile m F M) (hd : late d) (p : Bool) :
    Near (major m 0 F d (1/2)+shift m F d p) (target p) := by
  refine ⟨?_,?_,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  · rw [shift,target,← sub_eq_add_neg,sub_sub_sub_comm,Maple.pick_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [Maple.pick_norm]
    linarith only [lower_half hp hd,vector hp hd]
  all_goals cases p <;> norm_num [origin,Aspen.linear,target,Maple.pick,
    Complex.div_ofNat_im,Complex.div_ofNat_re,abs_div]

theorem rotation (hm : m ∈ Icc 2 3) (hd : late d) :
    ‖Clover.direction m 0 (d*(1/2))-1‖ ≤ 1/16 := by
  have hh : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have hn : 0 < (m:ℝ) := by linarith only [hh]
  have hu : polarUnit 0 = 1 := by apply Complex.ext <;>simp [polarUnit]
  rw [Maple.zero_direction,← hu]
  refine (Stem.polar_lip _ _).trans ?_
  rw [sub_zero,abs_of_pos (div_pos (mul_pos hd.1 (by norm_num)) hn),div_le_iff₀ hn]
  linarith only [hh,hd.2]

end
end VortexM2.Fir
