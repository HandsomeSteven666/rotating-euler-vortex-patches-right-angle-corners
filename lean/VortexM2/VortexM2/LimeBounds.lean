import VortexM2.LimeDistance

open Filter Set
namespace VortexM2.Lime
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Complex (log)

def gap (z v : ℂ) := ‖z+v‖*‖log (z+v)-log z‖

theorem Distances.zpos (h : Distances x e z V) : 0 < ‖z‖ :=
  (div_pos (mul_pos h.x_pos h.pos) (by norm_num)).trans_le h.short

theorem external (h : Distances x e z V) (hh : 6*e ≤ ‖z‖)
    (hc : z.re < 0 → ‖V‖ < |z.im|) : gap z V ≤ 9*e :=
  (BoundaryLog.outer_gap h.zpos (by linarith only [hh,h.shift]) hc).trans
    (by linarith only [h.shift])

theorem far (h : Distances x e z V) (hx : 24 ≤ x) : gap z V ≤ 9*e := by
  have ht := mul_le_mul_of_nonneg_right hx h.pos.le
  apply external h (by linarith only [h.short,ht])
  intro hh
  linarith only [h.im hh,ht,h.shift,h.pos]

theorem middle (h : Distances x e z V) (hx : 1 ≤ x) : gap z V ≤ 480*e := by
  rcases le_or_gt ‖z‖ (27*e) with hl|hl
  · have hg : 32*e ≤ 64*2*‖z‖ := by
      linarith only [h.short,mul_le_mul_of_nonneg_right hx h.pos.le]
    have hv := BoundaryLog.local_gap h.pos
      ⟨h.zpos,by linarith only [hl,h.pos]⟩ (v:=z+V)
      ((norm_add_le z V).trans (by linarith only [hl,h.shift,h.pos])) (by norm_num) hg
    exact hv.trans (by
      linarith only [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h.pos.le,h.pos])
  refine (external h (by linarith only [hl,h.pos]) ?_).trans (by linarith only [h.pos])
  intro hn
  have hh := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_neg hn] at hh
  linarith only [hl,h.im hn,hh,h.re,h.shift]

theorem near_one (h : Distances x e z V) (hx : x ≤ 1)
    (hr : 1 ≤ R) (hl : 1 ≤ R*x) : gap z V ≤ 9*e*(14+Real.log R) := by
  rcases le_or_gt ‖z‖ (6*e) with hu|hu
  · have hh := mul_le_mul_of_nonneg_left h.short
      (zero_le_one.trans hr)
    have ht := mul_le_mul_of_nonneg_right hl h.pos.le
    have hg : 32*(9*e/32) ≤ 64*R*‖z‖ := by linarith only [hh,ht,h.pos]
    have hv := BoundaryLog.local_gap (by linarith only [h.pos] : 0 < 9*e/32)
      ⟨h.zpos,by linarith only [hu,h.pos]⟩ (v:=z+V)
      ((norm_add_le z V).trans (by linarith only [hu,h.shift])) hr hg
    exact hv.trans_eq (by ring)
  apply (external h hu.le ?_).trans
  · linarith only [mul_nonneg h.pos.le (Real.log_nonneg hr),h.pos]
  intro hn
  have hh := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_neg hn] at hh
  linarith only [hu,hh,h.re,h.shift,h.pos,mul_le_mul_of_nonneg_right hx h.pos.le]

theorem narrow (h : Distances x e z V) (hx : Clover.floor ≤ x) (hu : x ≤ 1) :
    gap z V ≤ 630*e := by
  rw [Clover.floor,div_le_iff₀ (by norm_num),mul_comm] at hx
  refine (near_one h hu (by norm_num : (1:ℝ) ≤ 2^80) hx).trans ?_
  rw [Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h.pos.le,h.pos]

end
end VortexM2.Lime
