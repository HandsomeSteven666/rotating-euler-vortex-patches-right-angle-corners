import VortexM2.SixAngle

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def first (d s : ℝ) := if s ≤ d then 0 else
  if s ≤ Arch.mid then across s else earlyRay (Real.cos d) s

def last (d s : ℝ) := if s ≤ d then 0 else lateRay (Real.cos d) s

theorem first_int (hd : d ∈ Icc 0 Arch.mid) : Integrable (first d) phaseMeasure ∧
    (∫ s, first d s ∂phaseMeasure) ≤ 0 := by
  have h0 : IntervalIntegrable (fun _ => (0:ℝ)) volume 0 d := continuous_const.intervalIntegrable _ _
  have h1 : IntervalIntegrable across volume d Arch.mid := harm_int _ _ _ _ _
  have h2 : IntervalIntegrable (earlyRay (Real.cos d)) volume Arch.mid Real.pi := harm_int _ _ _ _ _
  obtain ⟨i,hi⟩ := Sharp.replace hd.1 h0 (g := first d) (fun _ hx => if_pos hx.2)
  obtain ⟨j,hj⟩ := Sharp.replace hd.2 h1 (g := first d)
    (fun _ hx => by rw [first,if_neg hx.1.not_le,if_pos hx.2])
  obtain ⟨k,hk⟩ := Sharp.replace Arch.mid_mem.2 h2 (g := first d)
    (fun _ hx => by rw [first,if_neg (hd.2.trans_lt hx.1).not_le,if_neg hx.1.not_le])
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp ((i.trans j).trans k),?_⟩
  rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals (i.trans j) k,
    ← intervalIntegral.integral_add_adjacent_intervals i j,hi,hj,hk,
    intervalIntegral.integral_zero,zero_add]
  exact early_int hd

theorem last_int (hd : d ∈ Icc 0 Real.pi) : Integrable (last d) phaseMeasure ∧
    (∫ s, last d s ∂phaseMeasure) ≤ 0 := by
  have h0 : IntervalIntegrable (fun _ => (0:ℝ)) volume 0 d := continuous_const.intervalIntegrable _ _
  have h1 : IntervalIntegrable (lateRay (Real.cos d)) volume d Real.pi := harm_int _ _ _ _ _
  obtain ⟨i,hi⟩ := Sharp.replace hd.1 h0 (g := last d) (fun _ hx => if_pos hx.2)
  obtain ⟨j,hj⟩ := Sharp.replace hd.2 h1 (g := last d) (fun _ hx => if_neg hx.1.not_le)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp (i.trans j),?_⟩
  rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals i j,hi,hj,
    intervalIntegral.integral_zero,zero_add,late_int]

end
end VortexM2.Six
