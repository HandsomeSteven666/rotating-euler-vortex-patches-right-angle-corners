import VortexM2.ElmLower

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

variable {w v : Packet} {ε δ : ℝ}

def bottom (m : ℕ) (w : Packet) (d : ℝ) :=
  (Ash.flux m 0 d start ((w 0 false).q start)+Ash.flux m 0 d start ((w 0 true).q start)).re

def top (m : ℕ) (F : ℝ → ℝ) (w : Packet) (d : ℝ) :=
  (approx m F d false ((w 0 false).p 96) ((w 0 false).q 96)+
    approx m F d true ((w 0 true).p 96) ((w 0 true).q 96)).re

def edge (m : ℕ) (F : ℝ → ℝ) (w : Packet) (d x ε : ℝ) :=
  ∀ p, ‖Ash.weight m 0 F d x p*(w 0 p).p x‖ ≤ ε

theorem split_pair {X Y U V : ℂ} (hu : ‖X-U‖ ≤ ε) (hv : ‖Y-V‖ ≤ ε) :
    |(X+Y).re-(U+V).re| ≤ 2*ε := by
  rw [← Complex.sub_re,add_sub_add_comm,two_mul]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add hu hv))

theorem bottom_error (hp : Profile m F M) (hd : late d)
    (he : edge m F w d start (12*start)) :
    |value m F w d start-bottom m w d| ≤ 2*(11/10^14) := by
  rw [value,Ash.branch,bottom,Ash.traceAt,Ash.traceAt,
    Ash.end_eq hp.order.1 hd.1 (Clover.floor_pos.trans_le Lime.begins),
    Ash.end_eq hp.order.1 hd.1 (Clover.floor_pos.trans_le Lime.begins)]
  exact split_pair (low_weight hp hd.phase _ _ _ (he false))
    (low_weight hp hd.phase _ _ _ (he true))

theorem top_error (hp : Profile m F M) (hd : late d)
    (he : edge m F w d 96 (2^36)) :
    |value m F w d 96-top m F w d| ≤ 2*(2^36/2^89) := by
  have hs : 96*d ≤ Real.pi := by linarith only [hd.2,Real.pi_gt_three]
  have hh (p : Bool) := (evaluation hp hd.phase hs p ((w 0 p).p 96) ((w 0 p).q 96)).trans
    (div_le_div_of_nonneg_right (he p) (by norm_num))
  rw [value,Ash.branch,top,Ash.traceAt,Ash.traceAt,
    Ash.end_eq hp.order.1 hd.1 (by norm_num : (0:ℝ)<96),
    Ash.end_eq hp.order.1 hd.1 (by norm_num : (0:ℝ)<96)]
  exact split_pair (hh false) (hh true)

theorem finish (hp : Profile m F M) (hd : late d)
    (h : Track (main m F d) start 96 (value m F w d 96-value m F v d start+s) ε)
    (hl : edge m F v d start (12*start)) (hu : edge m F w d 96 (2^36))
    (he : ε+|top m F w d-bottom m v d+s-y| ≤ 32/10^14) :
    Track (main m F d) start 96 y (55/10^14) := by
  apply h.round
  have hh := abs_sub_le (value m F w d 96-value m F v d start+s) (top m F w d-bottom m v d+s) y
  rw [add_sub_add_right_eq_sub,sub_sub_sub_comm] at hh
  have hv := abs_sub (value m F w d 96-top m F w d) (value m F v d start-bottom m v d)
  linarith only [hh,hv,he,bottom_error hp hd hl,top_error hp hd hu]

end
end VortexM2.Elm
