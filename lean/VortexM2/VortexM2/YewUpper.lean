import VortexM2.YewRatio

open Filter Set
namespace VortexM2.Yew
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

def upper (m : ℕ) (F : ℝ → ℝ) (y : ℝ) := major m 0 F (Willow.phase y) 96

theorem upper_eq (m : ℕ) (F : ℝ → ℝ) (y : ℝ) :
    upper m F y = 96*Maple.vector m F (Willow.phase y*96) := by
  rw [upper,major,Ash.foot,if_pos rfl]
  push_cast
  rfl

theorem bound (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    96 ≤ ‖96*high m y‖ ∧ ‖96*high m y-upper m F y‖ ≤ 96/2^74 ∧ 95 ≤ ‖upper m F y‖ := by
  have ha : 96 ≤ ‖96*high m y‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    norm_num [high,vec,Aspen.linear]
  have hb : ‖96*high m y-upper m F y‖ ≤ 96/2^74 := by
    rw [upper_eq,← mul_sub,norm_mul,Complex.norm_ofNat,norm_sub_rev]
    linarith only [(large hp hy).gap]
  exact ⟨ha,hb,by linarith only [Willow.norm_le_norm_sub_add (96*high m y) (upper m F y),ha,hb]⟩

theorem endRatio (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Ratio (shift m F (Willow.phase y) p/upper m F y) (96*high m y) (turn m p y) := by
  obtain ⟨ha,hb,hc⟩ := bound hp hy
  have hn : upper m F y ≠ 0 := norm_pos_iff.mp (by linarith only [hc])
  have hh := direction hp hy p
  have hs : ‖shift m F (Willow.phase y) p/upper m F y‖ ≤ 1/2 := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
    linarith only [hh.exact,hc]
  refine ⟨hs,by linarith only [ha],?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (shift m F (Willow.phase y) p) _).trans ?_
  have he (Z : ℂ) : 96*high m y*(Z/upper m F y)-Z =
      (96*high m y-upper m F y)*(Z/upper m F y) := by
    rw [sub_mul,mul_div_cancel₀ _ hn]
  rw [he,norm_mul]
  exact (add_le_add (mul_le_mul hb hs (norm_nonneg _) (by norm_num)) hh.gap).trans
    (by norm_num)

end
end VortexM2.Yew
