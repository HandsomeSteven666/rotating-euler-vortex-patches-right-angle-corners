import VortexM2.ScalarPhysical

open Set MeasureTheory Filter
namespace VortexM2.Scalar
open FiniteCert HatMesh
noncomputable section
variable {g : HatMesh} {k : ℕ} {s u x y : ℝ} {d : Data} {w : Array ℤ}

abbrev old := clampedCandidate oldCoefficients

theorem old_valid : Valid (physical 2 old) := by
  refine physical_int (Y := 16/5) (κ := 2) (by decide)
    (clampedCandidate_continuous oldCoefficients).measurable ?_
  intro s hs
  obtain ⟨h1,h2,h3⟩ := oldCenter_wide_cone hs
  exact ⟨h1,h3,h2⟩

theorem weight_two (s : ℝ) : Sector.weight 2 s = Real.exp (-s) := by
  norm_num [Sector.weight]

theorem kernel_two (x t s y : ℝ) : Sector.K 2 x t s y = kernelCorrected x t s y := by
  norm_num [Sector.K,Sector.height,weight_two,kernelCorrected,correctionH]

theorem boundary_two (F : ℝ → ℝ) (x t : ℝ) :
    boundaryMultiplier F x t = Sector.boundary 2 F x t := by
  unfold boundaryMultiplier Sector.boundary
  simp_rw [weight_two]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]

theorem source_two (F v : ℝ → ℝ) (x : ℝ) :
    continuousSourceRow F v x = Low.row 2 F v x := by
  by_cases h : x = 0
  · simp [continuousSourceRow,Low.row,Low.den,h]
  rw [continuousSourceRow,if_neg h,sourceDerivativeRow,Low.row,Sector.source,Low.den,
    intervalIntegral.integral_of_le Real.pi_pos.le]
  simp_rw [weight_two,kernel_two]
  unfold Sector.μ
  ring

theorem raw_two (x : PhaseInterval) (f : WeightedBanach) :
    Slice.raw f x = pair (physical 2 old x) f := by
  have he : oldCenter_multiplierMap x = Low.diag 2 old x := by
    change continuousNormalizedMultiplier old x = _
    rw [continuousNormalizedMultiplier,Low.diag,boundary_two]
  rw [Slice.raw,he,source_two,← physical_row,inv_neg]

theorem rows_two (h : Tests M2.mesh_ok (physical 2 old)) (hm : oldMultiplierAbs) :
    Quadrature M2.mesh_ok (m2T hm) :=
  h.rows old_valid fun f x => (Slice.raw_eq hm f x).trans (raw_two x f)

#print axioms rows_two

end
end VortexM2.Scalar
