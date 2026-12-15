import VortexM2.FivePiecewise

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def row (d a y : ℝ) := ∫ s in a..Real.pi, diff d s y

def box (d a l u : ℝ) := ∫ y in l..u, row d a y

theorem rect_int (hd : d ∈ Icc 0 Real.pi) (ha : 0 ≤ a) (z : ℝ) :
    Integrable (fun p : ℝ × ℝ => diff d p.1 p.2) ((arc a).prod (heightMeasure z)) := by
  have hi : Integrable (fun p : ℝ × ℝ => diff d p.1 p.2) (rect z) :=
    (test_int 5 z roof (height 5 roof) Arch.full_mem).sub
      (test_int 5 z level (height 5 level) hd)
  unfold arc heightMeasure
  rw [Measure.prod_restrict]
  unfold rect phaseMeasure heightMeasure at hi
  rw [Measure.prod_restrict] at hi
  exact IntegrableOn.mono_set hi (Set.prod_mono (Ioc_subset_Ioc_left ha) (Set.Subset.refl _))

theorem row_int (hd : d ∈ Icc 0 Real.pi) (ha : a ∈ Icc 0 Real.pi) (hz : 0 ≤ z) :
    IntervalIntegrable (row d a) volume 0 z := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz]
  apply (rect_int hd ha.1 z).integral_prod_right.congr
  filter_upwards with y
  rw [row,intervalIntegral.integral_of_le ha.2]

theorem box_eq (hd : d ∈ Icc 0 Real.pi) (ha : a ∈ Icc 0 Real.pi) (hz : 0 ≤ z) :
    (∫ s in a..Real.pi, vertical d z s) = box d a 0 z := by
  unfold vertical box row
  simp_rw [intervalIntegral.integral_of_le ha.2,intervalIntegral.integral_of_le hz]
  exact integral_integral_swap (f := fun s y => diff d s y) (rect_int hd ha.1 z)

theorem box_int (hd : d ∈ Icc 0 Real.pi) (ha : a ∈ Icc 0 Real.pi) :
    IntervalIntegrable (row d a) volume level roof := by
  apply (row_int hd ha (inside.1.trans inside.2).le).mono_set
  rw [uIcc_of_le inside.2.le,uIcc_of_le (inside.1.trans inside.2).le]
  exact Icc_subset_Icc_left inside.1.le

theorem box_sum (hd : d ∈ Icc 0 Real.pi) (hr : r ∈ Icc d Real.pi) :
    (∫ s in d..r, vertical d level s) + (∫ s in r..Real.pi, vertical d roof s) =
      box d d 0 level + box d r level roof := by
  have ha : r ∈ Icc 0 Real.pi := ⟨hd.1.trans hr.1,hr.2⟩
  have hi := vert_int hd inside.1.le
  have he := intervalIntegral.integral_add_adjacent_intervals (arc_int hi hd.1 hr.2 hr.1)
    (arc_int hi ha.1 le_rfl ha.2)
  rw [box_eq hd ha inside.1.le,box_eq hd hd inside.1.le] at he
  rw [box_eq hd ha (inside.1.trans inside.2).le,← he,add_assoc]
  unfold box
  rw [intervalIntegral.integral_add_adjacent_intervals (row_int hd ha inside.1.le)
    (box_int hd ha)]

def Rectangles : Prop := ∀ d ∈ Ioo 0 Real.pi, ∀ r ∈ Icc d Real.pi,
  box d d 0 level + box d r level roof ≤ 0

theorem split_iff : Split ↔ Rectangles := by
  unfold Split SplitAt Rectangles
  constructor <;> intro h d hd r hr
  · rw [← box_sum ⟨hd.1.le,hd.2.le⟩ hr]
    exact h d hd r hr
  rw [box_sum ⟨hd.1.le,hd.2.le⟩ hr]
  exact h d hd r hr

theorem five_of_rectangles (h : Rectangles) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 5 G Ω ∧ 1/4 < Ω :=
  five_of_split (split_iff.mpr h)

#print axioms box_sum
#print axioms split_iff
#print axioms five_of_rectangles

end
end VortexM2.Five
