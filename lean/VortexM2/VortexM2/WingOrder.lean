import VortexM2.BoundaryLogEvalDensity

open Set MeasureTheory Filter
namespace VortexM2.Wing
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}

def order (d : ℝ) : ℕ :=
  if d ≤ 1/2^80 then 0 else if d ≤ 1/2^41 then 1 else if d ≤ 1/2^28 then 2 else
  if d ≤ 1/2^22 then 3 else if d ≤ 1/2^18 then 4 else if d ≤ 1/2^15 then 5 else
  if d ≤ 1/2^12 then 7 else if d ≤ 1/2^10 then 9 else if d ≤ 1/2^8 then 12 else
  if d ≤ 1/2^7 then 15 else if d ≤ 1/2^6 then 19 else if d ≤ 1/2^5 then 25 else 38

def cost (d : ℝ) (n : ℕ) := 1008*(4*d)^n

set_option maxHeartbeats 550000 in
theorem fit (hd : 0 < d) (hu : 1/16 ≥ d) :
    96*d*cost d (order d) ≤ logCost := by
  have hh {B : ℝ} {n : ℕ} (hl : d ≤ B)
      (h : 96*B*cost B n ≤ logCost) : 96*d*cost d n ≤ logCost := by
    apply le_trans _ h
    unfold cost
    have hp := hd.trans_le hl
    gcongr
  unfold order
  by_cases h80 : d ≤ 1/2^80
  · rw [if_pos h80]
    exact hh h80 (by norm_num [cost,logCost])
  rw [if_neg h80]
  by_cases h41 : d ≤ 1/2^41
  · rw [if_pos h41]
    exact hh h41 (by norm_num [cost,logCost])
  rw [if_neg h41]
  by_cases h28 : d ≤ 1/2^28
  · rw [if_pos h28]
    exact hh h28 (by norm_num [cost,logCost])
  rw [if_neg h28]
  by_cases h22 : d ≤ 1/2^22
  · rw [if_pos h22]
    exact hh h22 (by norm_num [cost,logCost])
  rw [if_neg h22]
  by_cases h18 : d ≤ 1/2^18
  · rw [if_pos h18]
    exact hh h18 (by norm_num [cost,logCost])
  rw [if_neg h18]
  by_cases h15 : d ≤ 1/2^15
  · rw [if_pos h15]
    exact hh h15 (by norm_num [cost,logCost])
  rw [if_neg h15]
  by_cases h12 : d ≤ 1/2^12
  · rw [if_pos h12]
    exact hh h12 (by norm_num [cost,logCost])
  rw [if_neg h12]
  by_cases h10 : d ≤ 1/2^10
  · rw [if_pos h10]
    exact hh h10 (by norm_num [cost,logCost])
  rw [if_neg h10]
  by_cases h8 : d ≤ 1/2^8
  · rw [if_pos h8]
    exact hh h8 (by norm_num [cost,logCost])
  rw [if_neg h8]
  by_cases h7 : d ≤ 1/2^7
  · rw [if_pos h7]
    exact hh h7 (by norm_num [cost,logCost])
  rw [if_neg h7]
  by_cases h6 : d ≤ 1/2^6
  · rw [if_pos h6]
    exact hh h6 (by norm_num [cost,logCost])
  rw [if_neg h6]
  by_cases h5 : d ≤ 1/2^5
  · rw [if_pos h5]
    exact hh h5 (by norm_num [cost,logCost])
  rw [if_neg h5]
  exact hh hu (by norm_num [cost,logCost])

end
end VortexM2.Wing
