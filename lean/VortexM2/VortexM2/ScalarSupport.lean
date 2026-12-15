import VortexM2.ScalarSamples

open Set MeasureTheory Filter
namespace VortexM2.Scalar
open FiniteCert HatMesh
noncomputable section
variable {g : HatMesh} {k : ℕ} {s u x y : ℝ} {d : Data} {w : Array ℤ}

theorem track_fwd {a b : ℝ} (h : a < b) (hs : s ∈ track a b) :
    hatCoord s ∈ Ioo a b := by
  have h1 := hs.2
  unfold posn at h1
  exact ⟨sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr h)).mp h1.1),
    by linarith only [(div_lt_one (sub_pos.mpr h)).mp h1.2]⟩

theorem track_rev {a b : ℝ} (h : a < b) (hs : s ∈ track b a) :
    hatCoord s ∈ Ioo a b := by
  apply track_fwd h
  have he : posn a b s = 1-posn b a s := by
    unfold posn
    field_simp [sub_ne_zero.mpr h.ne',sub_ne_zero.mpr h.ne]
    ring
  refine ⟨hs.1,?_⟩
  rw [he]
  exact ⟨by linarith [hs.2.2],by linarith [hs.2.1]⟩

theorem off_cell {j : ℕ} (hk : k < 128) (hx : hatCoord s ∈ Icc (g.knot k) (g.knot (k+1)))
    (hne : j ≠ k) (rev : Bool) : piece g j rev s = 0 := by
  by_cases hj : j < 128
  · have he : hatCoord s ∉ Ioo (g.knot j) (g.knot (j+1)) := by
      intro h
      rcases lt_or_gt_of_ne hne with h'|h'
      · exact h.2.not_le ((g.mono h' hk.le).trans hx.1)
      exact h.1.not_le (hx.2.trans (g.mono h' hj.le))
    rw [piece,if_pos hj]
    split
    · exact indicator_of_not_mem (fun h => he (track_rev (g.inc _ hj) h)) _
    exact indicator_of_not_mem (fun h => he (track_fwd (g.inc _ hj) h)) _
  rw [piece,if_neg hj]

/-- All entries of a matrix row are fixed before any source integration. -/
def coeff (_G : Grid d w) (i : Idx) : Vec := fun j =>
  C d i j * (width w j + width w (j.val+1))⁻¹

theorem neighboring (a : Vec) (k : ℕ) :
    (∑ j : Idx, if j.val+1 = k then a j else 0) = sample a k := by
  cases k with
  | zero => simp [sample]
  | succ k =>
    by_cases hk : k < 128
    · rw [sample,dif_pos hk]
      have he (j : Idx) : j.val+1 = k+1 ↔ j = ⟨k,hk⟩ := by simp [Fin.ext_iff]
      simp only [he]
      simp
    have h (j : Idx) : j.val+1 ≠ k+1 := by omega
    simp only [h,if_false]
    simp [sample,hk]

end
end VortexM2.Scalar
