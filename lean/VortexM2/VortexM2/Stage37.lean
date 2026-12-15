import VortexM2.Stage36
import VortexM2.AxisInside

open Set MeasureTheory
namespace VortexM2
namespace Axis
noncomputable section

abbrev outer := Ioc (Corner.stop/2) Real.pi
theorem threshold : Corner.stop/2 = (2:ℝ)^(-65:ℤ) := by norm_num [Corner.stop]

theorem small2 {d : ℝ} (hd : d ∈ Zone) :
    (∫ s, |Dozen.defect d s| ∂phaseMeasure) ≤ |d * Dozen.B d| * (801/1000) :=
  inner2 Ridge.data2 hd

theorem small3 {d : ℝ} (hd : d ∈ Zone) :
    (∫ s, |Solo.defect d s| ∂phaseMeasure) ≤ |d * Solo.B d| * (801/1000) :=
  inner3 Ridge.data3 hd

def Exterior2 := ∀ d ∈ outer,
  (∫ s, |Dozen.defect d s| ∂phaseMeasure) ≤ |d * Dozen.B d| * (107/125)
def Exterior3 := ∀ d ∈ outer,
  (∫ s, |Solo.defect d s| ∂phaseMeasure) ≤ |d * Solo.B d| * (17/20)

theorem two (h : Exterior2) : Dozen.Bound := by
  intro d hd
  rcases le_or_gt d (Corner.stop/2) with hx|hx
  · exact (small2 ⟨hd.1,hx⟩).trans (mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _))
  exact h d ⟨hx,hd.2⟩

theorem three (h : Exterior3) : Solo.Bound := by
  intro d hd
  rcases le_or_gt d (Corner.stop/2) with hx|hx
  · exact (small3 ⟨hd.1,hx⟩).trans (mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _))
  exact h d ⟨hx,hd.2⟩

def Tests2 := ∀ d ∈ outer, ∃ r p a b,
  Clip.Bounds 2 Scalar.old (Fold.mix2 d) d (423/500) r p a b

def Tests3 := ∀ d ∈ outer, ∃ r p a b,
  Clip.Bounds 3 Solo.F (Fold.mix3 d) d (21/25) r p a b

theorem outer_phase {d : ℝ} (hd : d ∈ outer) : d ∈ Ioc 0 Real.pi :=
  ⟨lt_trans (by unfold Corner.stop; positivity) hd.1,hd.2⟩

theorem tests2 (h : Tests2) : Exterior2 := by
  intro d hd
  have hx := outer_phase hd
  have he := Fold.apply_gap Ridge.data2 hx (Clip.source2 d hx)
    (by constructor <;> norm_num : (423/500:ℝ) ∈ Icc 0 1)
    (Fold.combined2 Ridge.data2 Crest.lower2 d) (h d hd)
  rw [show (423/500:ℝ)+1/100 = 107/125 by norm_num] at he
  exact he

theorem tests3 (ht : Ridge.Trace3) (h : Tests3) : Exterior3 := by
  have hh : Margin.Center := ⟨fun d hd => (Crest.lower3 d hd).trans (le_abs_self _),ht⟩
  intro d hd
  have hx := outer_phase hd
  have he := Fold.apply_gap Ridge.data3 hx (Clip.source3 d hx)
    (by constructor <;> norm_num : (21/25:ℝ) ∈ Icc 0 1)
    (Fold.combined3 Ridge.data3 (Margin.estimates hh) hx.1) (h d hd)
  have ha : Solo.defect d = Clip.exactRow 3 Solo.F (Clip.single d) d := by
    funext s
    rw [Solo.defect,Clip.exactRow,Clip.single,mul_assoc (d*Solo.B d)]
  rw [ha]
  rw [show (21/25:ℝ)+1/100 = 17/20 by norm_num] at he
  exact he

end
end Axis

theorem strict_all_of_exterior_rows (hr : Dozen.Trace) (hb : Axis.Exterior2)
    (ht : Ridge.Trace3) (hz : Axis.Exterior3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_four_bounds hr (Axis.two hb) ht (Axis.three hz) m hm

theorem strict_all_of_axis (hr : Dozen.Trace) (hb : Axis.Tests2)
    (ht : Ridge.Trace3) (hz : Axis.Tests3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_exterior_rows hr (Axis.tests2 hb) ht (Axis.tests3 ht hz) m hm

#check strict_ge_four
#check strict_all_of_exterior_rows
#check strict_all_of_axis
#check Axis.threshold
#check Axis.estimate
#check Axis.direct_bound
#check Axis.mass2
#check Axis.mass3
#check Axis.small2
#check Axis.small3
#print Axis.Zone
#print Axis.outer
#print Axis.Exterior2
#print Axis.Exterior3
#print Axis.Tests2
#print Axis.Tests3
#print Dozen.Trace
#print Ridge.Trace3
#print axioms Axis.small2
#print axioms Axis.small3
#print axioms strict_ge_four
#print axioms strict_all_of_exterior_rows
#print axioms strict_all_of_axis

end VortexM2
