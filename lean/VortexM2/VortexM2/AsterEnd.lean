import VortexM2.AsterJoin
import VortexM2.AsterSlices

open Filter Set
namespace VortexM2.Aster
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

open Myrica (site)
open Willow (Close)
open Acacia (Pair)
open BoundaryLog (ratio)
open Cotinus (window)

abbrev topX := Real.exp 2
theorem top_pos : 0 < topX := Real.exp_pos _
theorem top_cap : topX ≤ 8 := by
  rw [topX,show (2:ℝ) = (2:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le
    (show Real.exp 1 ≤ 272/100 by linarith only [Real.exp_one_lt_d9]) _).trans (by norm_num)

theorem band (hd : window (site y)) (hy : y ∈ Icc (-1:ℝ) 1) :
    Wisteria.Band (site y) topX := by
  refine ⟨hd,?_,le_rfl,top_cap.trans (by norm_num)⟩
  rw [site,Sap.time,Grove.angle,Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne',Real.log_exp]
  linarith only [(Myrica.outer_mem hy).2]

theorem radius_eq (hm : 2 ≤ m) (hd : 0 < d) (F : ℝ → ℝ) (p : Bool) :
    ratio (vertex m F d p) (Clover.direction m 0 (d*topX)) (rad m (F (d*topX))) =
      shift m F d p/major m 0 F d topX := by
  have hn : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he : (↑(d/m:ℝ):ℂ) ≠ 0 := by exact_mod_cast (div_pos hd hn).ne'
  have hc := Ash.direction_ne m 0 (d*topX)
  have hb := Ash.base_eq hm hd top_pos F 0
  rw [Maple.base,Maple.scale,if_pos rfl,Complex.ofReal_one,one_mul,Clover.phase,
    chord,one_mul] at hb
  have ht := Ash.gap_eq m 0 F d topX p
  rw [Maple.gap,Maple.step,div_mul_eq_mul_div] at ht
  rw [ratio,← div_div_div_cancel_right₀ he,ht,hb,mul_div_mul_left _ _ hc]

theorem response_form (hp : Profile m F M) (h : Wisteria.Band d topX)
    (p : Bool) :
    Ash.response m 0 F d topX p =
      (major m 0 F d topX+shift m F d p)*Complex.log (1+shift m F d p/major m 0 F d topX) := by
  have hd := h.win
  have hm := hp.order.1
  have hn : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he := div_pos hd.1 hn
  have hc := Ash.direction_ne m 0 (d*topX)
  have hl := h.small hp p
  have h₀ := Ash.weighted hm hd.1 top_pos F 0 p
  rw [Maple.scale,if_pos rfl,Complex.ofReal_one,one_mul,one_mul] at h₀
  rw [Ash.response,← radius_eq hm hd.1 F p,← hl.phase,BoundaryLog.delta]
  have hz := Clover.log_sub he hl.ne
    ((rad m (F (d*topX)):ℂ)-vertex m F d p*Clover.direction m 0 (d*topX))
  rw [Clover.phi,← mul_sub] at hz
  have hq := (div_eq_iff (by exact_mod_cast he.ne' : (↑(d/m:ℝ):ℂ) ≠ 0)).mpr
    (hz.trans (mul_comm _ _))
  rw [Clover.response,Clover.phase,Clover.phase,chord,chord,one_mul,← hq,← div_mul_eq_mul_div]
  rw [Clover.phase,chord] at h₀
  rw [← h₀,mul_assoc,mul_div_cancel_left₀ _ hc]


def upper (m : ℕ) (F : ℝ → ℝ) (y : ℝ) := major m 0 F (site y) topX

theorem upper_eq (m : ℕ) (F : ℝ → ℝ) (y : ℝ) :
    upper m F y = (topX:ℂ)*Maple.vector m F (site y*topX) := by
  rw [upper,major,Ash.foot,if_pos rfl]

theorem ratio_bound (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hd : window (site y)) (p : Bool) :
    ‖shift m F (site y) p/upper m F y‖ ≤ 1/4 := by
  rw [upper,← radius_eq hp.order.1 hd.1]
  exact ((band hd hy).small hp p).size

theorem floor (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hd : window (site y)) : 8 ≤ ‖upper m F y‖ := by
  rw [upper_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos top_pos]
  exact (band hd hy).floor hp

end
end VortexM2.Aster
