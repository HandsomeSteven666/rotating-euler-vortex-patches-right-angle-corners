import VortexM2.ScalarCoord

open Set MeasureTheory Filter
namespace VortexM2.Scalar
open FiniteCert HatMesh
noncomputable section
variable {g : HatMesh} {k : ℕ} {s u x y : ℝ} {d : Data} {w : Array ℤ}

variable {a b : ℝ}

/-- Either orientation is permitted. On a descending half-hat the two
endpoints are interchanged, so its parameter still has weight 2t. -/
def posn (a b s : ℝ) := (hatCoord s-a)/(b-a)
def track (a b : ℝ) := {s : ℝ | s ∈ Ioo 0 Real.pi ∧ posn a b s ∈ Ioo 0 1}
def path (a b t : ℝ) := (1-t)*a+t*b

theorem path_inside (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hne : a ≠ b) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    path a b t ∈ Ioo 0 1 := by
  have h0 := ht.1
  have h1 := sub_pos.mpr ht.2
  unfold path
  rcases lt_or_gt_of_ne hne with hl|hl
  · have h := mul_pos h0 (sub_pos.mpr hl)
    have h' := mul_pos h1 (sub_pos.mpr hl)
    exact ⟨by linarith only [ha.1,h],by linarith only [hb.2,h']⟩
  have h := mul_pos h0 (sub_pos.mpr hl)
  have h' := mul_pos h1 (sub_pos.mpr hl)
  exact ⟨by linarith only [hb.1,h'],by linarith only [ha.2,h]⟩

theorem param_deriv (a b : ℝ) (hs : s ∈ Ioo 0 Real.pi) :
    HasDerivAt (posn a b) (jac s/(b-a)) s :=
  ((coord hs).1.sub_const a).div_const _

theorem track_meas (a b : ℝ) : MeasurableSet (track a b) := by
  apply IsOpen.measurableSet
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  exact inter_mem (isOpen_Ioo.mem_nhds hs.1)
    ((param_deriv a b hs.1).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hs.2))

theorem track_deriv (a b : ℝ) (s : ℝ) (hs : s ∈ track a b) :
    HasDerivWithinAt (posn a b) (jac s/(b-a)) (track a b) s :=
  (param_deriv a b hs.1).hasDerivWithinAt

theorem track_inj (hne : a ≠ b) : InjOn (posn a b) (track a b) := by
  intro x hx y hy he
  unfold posn at he
  exact monotone.injOn (Ioo_subset_Icc_self hx.1) (Ioo_subset_Icc_self hy.1)
    (sub_left_inj.mp ((div_left_inj' (sub_ne_zero.mpr hne.symm)).mp he))

theorem track_image (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hne : a ≠ b) : posn a b '' track a b = Ioo 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨s,hs,rfl⟩
    exact hs.2
  intro t ht
  have hu := path_inside ha hb hne ht
  have he : posn a b (phaseOf (path a b t)) = t := by
    rw [posn,phaseOf_eq (Ioo_subset_Icc_self hu),div_eq_iff (sub_ne_zero.mpr hne.symm),path]
    ring
  exact ⟨_,⟨open_coord hu,he.symm ▸ ht⟩,he⟩

theorem path_posn (hne : a ≠ b) (s : ℝ) : path a b (posn a b s) = hatCoord s := by
  unfold posn path
  field_simp [sub_ne_zero.mpr hne.symm]
  ring

end
end VortexM2.Scalar
