import VortexM2.ElmMain

open Filter Set
namespace VortexM2.Elm
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog (Small ratio)
open Ash (major shift)

theorem at_end (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi) (hs : 96*d ≤ Real.pi)
    (p : Bool) :
    let u := vertex m F d p
    let c := Clover.direction m 0 (d*96)
    let r := rad m (F (d*96))
    Small u c r ∧ ‖ratio u c r‖ ≤ 1/8 := by
  have hm := le_trans (by decide : 1 ≤ 2) hp.order.1
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he := div_pos hd.1 hm'
  have ht : d*96 ∈ Ioc 0 Real.pi := ⟨mul_pos hd.1 (by norm_num),by rwa [mul_comm]⟩
  have hu := Lime.near hp hd p
  have hr : 0 ≤ rad m (F (d*96)) := (Real.exp_pos _).le
  have hh := BoundaryLog.small_of_far hm ht (le_of_eq (mul_comm 96 d))
    (hu.trans (by rw [mul_div_assoc];linarith only [he])) 0 hr
  refine ⟨hh,?_⟩
  have hb := BoundaryLog.separation hm ht 0 hr
  rw [show d*96/(4*m:ℝ) = 24*(d/m) by ring] at hb
  rw [ratio,norm_div,norm_mul,Ash.direction_norm,mul_one,Clover.direction,div_le_iff₀
    (norm_pos_iff.mpr hh.ne)]
  exact hu.trans ((le_of_eq (by ring : 3*(d/m) = 1/8*(24*(d/m)))).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num)))

theorem radius_eq (hm : 2 ≤ m) (hd : 0 < d) (F : ℝ → ℝ) (p : Bool) :
    ratio (vertex m F d p) (Clover.direction m 0 (d*96)) (rad m (F (d*96))) =
      shift m F d p/major m 0 F d 96 := by
  have hn : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he : (↑(d/m:ℝ):ℂ) ≠ 0 := by exact_mod_cast (div_pos hd hn).ne'
  have hc := Ash.direction_ne m 0 (d*96)
  have hb := Ash.base_eq hm hd (by norm_num : (0:ℝ) < 96) F 0
  rw [Maple.base,Maple.scale,if_pos rfl,Complex.ofReal_one,one_mul,Clover.phase,
    chord,one_mul] at hb
  have ht := Ash.gap_eq m 0 F d 96 p
  rw [Maple.gap,Maple.step,div_mul_eq_mul_div] at ht
  rw [ratio,← div_div_div_cancel_right₀ he,ht,hb,mul_div_mul_left _ _ hc]

theorem response_form (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi) (hs : 96*d ≤ Real.pi)
    (p : Bool) :
    Ash.response m 0 F d 96 p =
      (major m 0 F d 96+shift m F d p)*Complex.log (1+shift m F d p/major m 0 F d 96) := by
  have hm := hp.order.1
  have hn : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he := div_pos hd.1 hn
  have hc := Ash.direction_ne m 0 (d*96)
  have hl := (at_end hp hd hs p).1
  have h₀ := Ash.weighted hm hd.1 (by norm_num : (0:ℝ)<96) F 0 p
  rw [Maple.scale,if_pos rfl,Complex.ofReal_one,one_mul,one_mul] at h₀
  rw [Ash.response,← radius_eq hm hd.1 F p,← hl.phase,BoundaryLog.delta]
  have hz := Clover.log_sub he hl.ne
    ((rad m (F (d*96)):ℂ)-vertex m F d p*Clover.direction m 0 (d*96))
  rw [Clover.phi,← mul_sub] at hz
  have hq := (div_eq_iff (by exact_mod_cast he.ne' : (↑(d/m:ℝ):ℂ) ≠ 0)).mpr
    (hz.trans (mul_comm _ _))
  rw [Clover.response,Clover.phase,Clover.phase,chord,chord,one_mul,← hq,← div_mul_eq_mul_div]
  rw [Clover.phase,chord] at h₀
  rw [← h₀,mul_assoc,mul_div_cancel_left₀ _ hc]

end
end VortexM2.Elm
