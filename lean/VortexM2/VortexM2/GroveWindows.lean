import VortexM2.GroveScaled

open Set MeasureTheory Filter
namespace VortexM2.Grove
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog PanelTrace
open Graded (edge place windows)
open Sap (knot)

def splitAt := 1+Real.log 96
def span (L : ℝ) := L-splitAt

theorem split_range : splitAt ∈ Ioo (11/2:ℝ) (23/4) := by
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2^26)
    (by norm_num : (2:ℝ)^26 ≤ 96^4)
  have hu := Real.log_le_log (by norm_num : (0:ℝ) < 96^3)
    (by norm_num : (96:ℝ)^3 ≤ 2^20)
  rw [Real.log_pow,Real.log_pow] at hl hu
  push_cast at hl hu
  unfold splitAt
  constructor <;> linarith only [hl,hu,Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem in_window (i : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) :
    place i x ∈ Icc (edge i) (edge (i+1)) := by
  have he := locate_range (a:=windows.edge i) (windows.step i) hx
  rw [windows.last] at he
  exact he

theorem phase (L : ℝ) : 96*Limit.angle L = angle (span L) := by
  rw [Limit.angle,angle,span,splitAt,show -(L-(1+Real.log 96)) = (1-L)+Real.log 96 by ring,
    Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 96)]
  ring

theorem time_phase (L : ℝ) : Sap.time (96*Limit.angle L) = span L := by
  rw [phase,angle,Sap.time,Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

theorem has_far : 96*Limit.angle L < Real.pi ↔ splitAt < L := by
  rw [phase,angle,mul_lt_iff_lt_one_right Real.pi_pos,Real.exp_lt_one_iff,neg_lt_zero,span,
    sub_pos]

def range : ℕ → ℕ × ℕ
  | 3 => (0,1)
  | 4 => (1,3)
  | 5 => (3,5)
  | 6 => (5,6)
  | 7 => (6,8)
  | 8 => (8,9)
  | _ => (9,9)

theorem pair_range (hi : 3 ≤ i) (hu : i < 10) (hk : k < 10)
    (hl : L ∈ Icc (edge i) (edge (i+1))) (hs : span L ∈ Icc (knot k) (knot (k+1))) :
    k ∈ Icc (range i).1 (range i).2 := by
  have h := split_range
  constructor
  · by_contra! hh
    have hv := hs.2.trans (Sap.knot_mono.monotone (show k+1 ≤ (range i).1 by omega))
    have ha := hl.1
    unfold span at hv
    interval_cases i <;> norm_num [range,knot,edge] at hh hv ha <;>
      linarith only [hv,ha,h.1,h.2]
  · by_contra! hh
    have hv := (Sap.knot_mono.monotone (show (range i).2+1 ≤ k by omega)).trans hs.1
    have ha := hl.2
    unfold span at hv
    interval_cases i <;> norm_num [range,knot,edge] at hh hv ha <;>
      first | omega | linarith only [hv,ha,h.1,h.2]

theorem count : 3 + (∑ i ∈ Finset.Ico 3 10, ((range i).2+1-(range i).1)) = 19 := by
  decide +kernel

end
end VortexM2.Grove
