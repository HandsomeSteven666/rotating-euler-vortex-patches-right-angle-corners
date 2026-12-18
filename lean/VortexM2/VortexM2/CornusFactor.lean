import VortexM2.CornusCheck

open Filter Set
namespace VortexM2.Cornus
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

open Myrica (site theta)
open Willow (Close)
open Aster (topX)
def edge (p : Bool) := if p then topX else 1/2

theorem recover (hq : ‖Z‖ = 1) (hz : Z*X = conj X)
    (hw : 1/4 ≤ ‖W‖) (he : ‖X-W‖ ≤ 1/2^70)
    (ht : ‖U*W-conj W‖ ≤ 1/2^80) :
    ‖Z-U‖ ≤ 1/2^66 := by
  have hh := norm_sub_le (Z*W-conj W) (U*W-conj W)
  rw [sub_sub_sub_cancel_right,← sub_mul,norm_mul] at hh
  have hb : ‖Z*W-conj W‖ ≤ 1/2^70+1/2^70 := by
    rw [show Z*W-conj W = Z*(W-X)+conj (X-W) by rw [mul_sub,hz,map_sub];ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,hq,one_mul,Complex.norm_conj,norm_sub_rev]
    exact add_le_add he he
  linarith only [hh,hb,ht,mul_le_mul_of_nonneg_left hw (norm_nonneg (Z-U))]

theorem solution (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    let Z := Clover.direction m 0 (site y*edge p)^2
    let X := offset p*Ulmus.inner m F (site y*edge p)
    Z*X = conj X := by
  have hs := (Myrica.phase (Myrica.outer_mem hy)).1
  have he : 0 < edge p := by cases p <;> simp [edge,topX,Real.exp_pos]
  have hb := Ulmus.phase_eq (F:=F) hp.order.1 (mul_pos (show 0 < site y from hs) he)
  have hc : conj (offset p) = offset p := by cases p <;> norm_num [offset,map_ofNat]
  dsimp only
  rw [Maple.zero_direction,mul_left_comm,map_mul,hc]
  exact congrArg (offset p * ·) hb

theorem near (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    1/4 ≤ ‖base m p y‖ ∧
    ‖offset p*Ulmus.inner m F (site y*edge p)-base m p y‖ ≤ 1/2^70 := by
  let G := (offset p:ℂ)*(edge p:ℂ)*Maple.vector m F (site y*edge p)
  have hv : Close G ((val m p).val y) 25 (1/2^69) := by
    cases p
    · have hb := Aster.small hp hy
      have hg : G = Maple.vector m F (site y*(1/2)) := by
        simp only [G,offset,edge,if_false,Bool.false_eq_true]
        push_cast
        ring
      rw [hg]
      exact ⟨hb.exact.trans (by norm_num),hb.approx.trans (by norm_num),hb.gap.trans (by norm_num)⟩
    · have hg : G = Aster.upper m F y := by simp [G,offset,edge,Aster.upper_eq]
      rw [hg]
      exact Cytisus.high hp hy
  have ha := (Myrica.small_angle hp hy).mul hv
  constructor
  · have ho : 1 ≤ ‖offset p‖ := by cases p <;> norm_num [offset]
    have hh := Willow.norm_le_norm_sub_add (offset p) (base m p y)
    rw [base,sub_add_cancel_left,norm_neg] at hh
    unfold base
    linarith only [ho,hh,ha.approx]
  rw [show offset p*Ulmus.inner m F (site y*edge p) =
    offset p+(↑(site y/m:ℝ):ℂ)*G by unfold Ulmus.inner G;push_cast;ring,base,
      add_sub_add_left_eq_sub]
  exact ha.gap.trans (by norm_num)

end
end VortexM2.Cornus
