import VortexM2.AcaciaRatio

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

open Fir (origin target Near compare approx)
open Complex (log)
open Sorbus (site window)
theorem rotation (hm : m ∈ Icc 2 3) (hd : Ulmus.window d) :
    ‖Clover.direction m 0 (d*(1/2))-1‖ ≤ 1/16 := by
  have hh : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have hn : 0 < (m:ℝ) := by linarith only [hh]
  have hu : polarUnit 0 = 1 := by apply Complex.ext <;>simp [polarUnit]
  rw [Maple.zero_direction,← hu]
  refine (Stem.polar_lip _ _).trans ?_
  rw [sub_zero,abs_of_pos (div_pos (mul_pos hd.1 (by norm_num)) hn),div_le_iff₀ hn]
  linarith only [hh,hd.2]

theorem cancel (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    let B := major m 0 F (site y) (1/2)
    let A := B+shift m F (site y) p
    Ash.response m 0 F (site y) (1/2) p = A*(log A-log B) := by
  have hm := hp.order.1
  have hx : (0:ℝ) < 1/2 := by norm_num
  have hc := rotation hp.order (window hy)
  have ha := Ash.weighted hm (window hy).1 hx F 0 p
  have hb := Ash.base_eq hm (window hy).1 hx F 0
  rw [Maple.scale,if_pos rfl,Complex.ofReal_one,one_mul,one_mul] at ha
  rw [Maple.base,Maple.scale,if_pos rfl,Complex.ofReal_one,one_mul] at hb
  dsimp only
  rw [Ash.response,Clover.response,← ha,hb,(base_near hp hy).move hc,
    (shifted_near hp hy p).move hc,add_sub_add_right_eq_sub,mul_assoc,
    mul_div_cancel_left₀ _ (Ash.direction_ne _ _ _)]

theorem error (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    ‖Ash.response m 0 F (site y) (1/2) p-Fir.approx m F (site y) p‖ ≤ 1/2^62 := by
  have ha := shifted_near hp hy p
  have hb := base_near hp hy
  rw [cancel hp hy p]
  simp only [Fir.approx,← mul_sub,norm_mul]
  exact (mul_le_mul ha.max (compare ha hb) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem estimate (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) (D C : ℂ) :
    ‖Ash.endValue m 0 F (site y) (1/2) p D C-Fir.edge m F (site y) p D C‖ ≤
      ‖Ash.weight m 0 F (site y) (1/2) p*D‖/2^62 := by
  change ‖Clover.direction m 0 ((site y)*(1/2))^2*
    (Ash.weight m 0 F (site y) (1/2) p*D*Ash.response m 0 F (site y) (1/2) p+C)-_‖ ≤ _
  rw [Fir.edge,Ash.flux,← mul_sub,add_sub_add_right_eq_sub,← mul_sub,norm_mul,norm_pow,
    Ash.direction_norm,one_pow,one_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left (error hp hy p) (norm_nonneg _)).trans_eq (by ring)

end
end VortexM2.Acacia
