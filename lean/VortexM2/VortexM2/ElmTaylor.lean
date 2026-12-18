import VortexM2.ElmEndpoint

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

open Ash (major shift)

def logPart (B T : ℂ) := (B+T)*Complex.logTaylor 33 (T/B)

theorem taylor (hz : ‖z‖ ≤ 1/8) :
    ‖Complex.log (1+z)-Complex.logTaylor 33 z‖ ≤ 1/2^99 := by
  have ha : 1/2 ≤ 1-‖z‖ := by linarith only [hz]
  have hb := one_div_le_one_div_of_le (by norm_num) ha
  rw [one_div] at hb
  norm_num at hb
  refine (Complex.norm_log_sub_logTaylor_le 32 (z:=z) (by linarith only [hz])).trans ?_
  rw [div_le_iff₀ (by positivity)]
  push_cast
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz 33) hb (by positivity)
    (by positivity)).trans (by norm_num)

theorem upper (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi) (hs : 96*d ≤ Real.pi)
    (p : Bool) :
    ‖Ash.response m 0 F d 96 p-logPart (major m 0 F d 96) (shift m F d p)‖ ≤ 1/2^89 := by
  have hm := hp.order.1
  have hh := (at_end hp hd hs p).2
  rw [radius_eq hm hd.1] at hh
  have ht : ‖shift m F d p‖ ≤ 6 := by
    rw [shift,norm_neg,Maple.pick_norm]
    exact Maple.vector_size hm hp.graph.frame hd
  have hv : d*96 ∈ Ioc 0 Real.pi := ⟨mul_pos hd.1 (by norm_num),by rwa [mul_comm]⟩
  have hb : ‖major m 0 F d 96‖ ≤ 96*6 := by
    rw [major,Ash.foot,if_pos rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ)<96)]
    exact mul_le_mul_of_nonneg_left (Maple.vector_size hm hp.graph.frame hv) (by norm_num)
  rw [response_form hp hd hs,logPart,← mul_sub,norm_mul]
  exact (mul_le_mul ((norm_add_le _ _).trans (add_le_add hb ht))
    (taylor hh) (norm_nonneg _) (by norm_num)).trans (by norm_num)

def approx (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (p : Bool) (D C : ℂ) :=
  Ash.flux m 0 d 96 (Ash.weight m 0 F d 96 p*D*
    logPart (major m 0 F d 96) (shift m F d p)+C)

theorem evaluation (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi) (hs : 96*d ≤ Real.pi)
    (p : Bool) (D C : ℂ) :
    ‖Ash.endValue m 0 F d 96 p D C-approx m F d p D C‖ ≤
      ‖Ash.weight m 0 F d 96 p*D‖/2^89 := by
  change ‖Clover.direction m 0 (d*96)^2*
    (Ash.weight m 0 F d 96 p*D*Ash.response m 0 F d 96 p+C)-_‖ ≤ _
  rw [approx,Ash.flux,← mul_sub,add_sub_add_right_eq_sub,← mul_sub,norm_mul,norm_pow,
    Ash.direction_norm,one_pow,one_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left (upper hp hd hs p) (norm_nonneg _)).trans_eq (by ring)

end
end VortexM2.Elm
