import VortexM2.SignedDensityPureCert
import VortexM2.RoundedBudgets

namespace VortexM2

/-- Raw moment of the left endpoint of cell k. The hat at the origin is absent. -/
def leftMoment30 (k : ℕ) : ℤ :=
  if k == 0 then 0 else signedDensityMoment30 (k-1)

def localMoment30 (k : ℕ) : ℤ :=
  m2Envelope6.getD k 0 * 10^24 + max (leftMoment30 k) (signedDensityMoment30 k)

/-- Read off the actual entry. An out-of-range default cannot certify a missing moment. -/
private theorem moment_get (k : ℕ) (h : k < 128) :
    ((List.range 128).map signedDensityMoment30).toArray.getD k 0 =
      signedDensityMoment30 k := by
  simp [Array.getD, h]

theorem m2_grid_entry (i : Fin 128) :
    hatGridOK i.val = true := by
  have h := m2_prefix32_grid
  unfold checkHatGrid at h
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i.val (List.mem_range.mpr i.isLt)

/-- The proof of this implication does not require compiled evaluation.
The two Boolean hypotheses are separated from the continuous operator analysis. -/
theorem m2_moments_of_checks
    (hs : checkAll128SignedDensityS = true)
    (hz : checkAll128SignedDensityZT = true) (i : Fin 128) :
    signedDensitySRow27 i.val ≤ 204 * 10^26 ∧
    signedDensityMoment30 i.val ≤ 805 * 10^27 ∧
    localMoment30 i.val ≤ 8527 * 10^26 := by
  have hi := List.mem_range.mpr i.isLt
  unfold checkAll128SignedDensityS at hs
  have h1 := of_decide_eq_true (List.all_eq_true.mp hs i.val hi)
  unfold checkAll128SignedDensityZT at hz
  have h2 := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hz).2 i.val hi
  have hprev : i.val - 1 < 128 := by omega
  simp only [decide_eq_true_eq, moment_get _ i.isLt, moment_get _ hprev] at h2
  exact ⟨h1,h2⟩

/-- At the stated decimal scales, each pair of rows satisfies both rounded
bounds, with the Neumann correction charged exactly once. -/
theorem m2_finite_moment_caps
    (hs : checkAll128SignedDensityS = true)
    (hz : checkAll128SignedDensityZT = true) (i j : Fin 128) :
    1 + ((signedDensitySRow27 i.val : ℝ) / 10^27) / (1 - 4/1000) ≤ 43/2 ∧
    (localMoment30 i.val : ℝ) / 10^30 +
      (4/1000) * ((signedDensityMoment30 j.val : ℝ) / 10^30) / (1 - 4/1000) ≤
      107/125 := by
  obtain ⟨h1,_,h2⟩ := m2_moments_of_checks hs hz i
  have h3 := (m2_moments_of_checks hs hz j).2.1
  have a : (signedDensitySRow27 i.val : ℝ) ≤ 204 * 10^26 := by exact_mod_cast h1
  have b : (localMoment30 i.val : ℝ) ≤ 8527 * 10^26 := by exact_mod_cast h2
  have c : (signedDensityMoment30 j.val : ℝ) ≤ 805 * 10^27 := by exact_mod_cast h3
  constructor
  · apply le_trans (b := 1 + ((204 : ℝ) * 10^26 / 10^27) / (1 - 4/1000))
    · gcongr
    · norm_num
  · apply le_trans (b := ((8527 : ℝ) * 10^26) / 10^30 +
          (4/1000) * ((805 * 10^27) / 10^30) / (1 - 4/1000))
    · gcongr
    · norm_num

#print axioms m2_grid_entry
#print axioms m2_moments_of_checks
#print axioms m2_finite_moment_caps
end VortexM2
