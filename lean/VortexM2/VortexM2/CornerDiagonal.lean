import VortexM2.CornerUpper

open Set MeasureTheory Filter
namespace VortexM2.Corner
open Sector Scalar
noncomputable section
variable {d t y s x a b z : ℝ}

theorem signed (hd : d ∈ Zone) :
    boundaryMultiplier old d (old d)/(d*endpointWeight d) ∈ Icc (3/40:ℝ) (2/5) := by
  have hl : 0 < endpointWeight d := by linarith only [credit hd]
  have hh : 0 < d * endpointWeight d := mul_pos hd.1 hl
  rw [boundary_two,Sector.boundary]
  change 1/(4*Real.pi)*(∫ s, J d s ∂phaseMeasure)/(d*endpointWeight d) ∈ _
  rw [one_div,inv_mul_eq_div,mem_Icc,le_div_iff₀ hh,div_le_iff₀ hh,
    le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact ⟨lower hd,upper hd⟩

theorem two_diag (hd : d ∈ Zone) : Low.diag 2 old d ∈ Icc (3/40:ℝ) (2/5) := by
  rw [Low.diag,if_neg hd.1.ne',← boundary_two]
  exact signed hd

def Exterior := ∀ d ∈ Ioc stop Real.pi,
  |boundaryMultiplier old d (old d)/(d*endpointWeight d)| ∈ Icc (57/2500:ℝ) (2/5)

theorem multiplier (e : Exterior) : oldMultiplierAbs := by
  intro d hd
  change |boundaryMultiplier old d (old d)/(d*endpointWeight d)| ∈ _
  rcases le_or_gt d stop with h|h
  · obtain ⟨ha,hb⟩ := signed ⟨hd.1,h⟩
    rw [abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 3/40).trans ha)]
    exact ⟨le_trans (by norm_num) ha,hb⟩
  exact e d ⟨h,hd.2⟩

#print axioms signed
#print axioms two_diag
#print axioms multiplier

end
end VortexM2.Corner
