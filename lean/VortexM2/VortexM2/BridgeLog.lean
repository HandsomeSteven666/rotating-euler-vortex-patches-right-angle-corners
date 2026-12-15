import VortexM2.BridgeShift

open Set MeasureTheory Filter
namespace VortexM2.Bridge
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ}

theorem primitive0_le (h : Frame P G Y) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    |primitive0 P a - primitive0 P b| ≤ 9 * |a-b| := by
  have hf (x y : ℝ) := (f0_cont h).intervalIntegrable (μ:=volume) x y
  rw [primitive0,primitive0,← intervalIntegral.integral_add_adjacent_intervals (hf 0 b) (hf b a),
    add_sub_cancel_left,← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  intro z hz
  rw [Real.norm_eq_abs]
  exact f0_bound h ⟨(le_min hb.1 ha.1).trans hz.1.le,hz.2.trans (max_le hb.2 ha.2)⟩

def constB (m : ℕ) (P G : ℝ → ℝ) :=
  Tail.momentB m G Tail.cut + Real.log Tail.cut - Real.log R - 1 + Real.log 2 -
    Real.log Real.pi - primitive0 P (centerZ Tail.cut)

def codeB (m : ℕ) (P G : ℝ → ℝ) (z : ℝ) :=
  constB m P G + primitive0 P (shift z (Real.log R))

theorem log_eq (h : Tiny d) (m : ℕ) (P G : ℝ → ℝ) :
    edgePart m P G (start d) = ell d + constB m P G +
      primitive0 P (centerZ (d*R)) + Real.log (fac d) := by
  rw [edgePart,Real.log_div pc.ne' h.mem.1.ne',start,Real.log_mul rp.ne' h.angle.1.ne',
    mul_comm R d,split h.angle,constB]
  ring

theorem code_error (hg : Frame P G Y) (h : Tiny d) (hm : 2 ≤ m) :
    |Tail.momentB m G (start d) - (ell d + codeB m P G (centerZ d))| ≤ 630*Tail.cut := by
  have hh := change_B hg hm h.mem
  rw [log_eq h] at hh
  have hu := shift_range h.zsmall le_rfl
  have ha := primitive0_le hg (zmem (s:=d*R) (by rw [mul_comm];exact h.rng))
    ⟨hu.1.le,hu.2.trans (by norm_num)⟩
  have hb := ha.trans (mul_le_mul_of_nonneg_left (shift_diff h (s:=R) ⟨rp,le_rfl⟩) (by norm_num))
  have hc := (fac_log h.angle).trans h.low
  rw [codeB,abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp hb).1,
    (abs_le.mp hb).2,(abs_le.mp hc).1,(abs_le.mp hc).2,pc]

end
end VortexM2.Bridge
