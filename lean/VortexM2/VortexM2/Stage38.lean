import VortexM2.Stage37
import VortexM2.SpanInside

open Set MeasureTheory
namespace VortexM2
namespace Span
noncomputable section

abbrev outer := Ioc ((2:ℝ)^(-32:ℤ)) Real.pi

theorem small2 {d : ℝ} (hd : d ∈ range) :
    (∫ s, |Dozen.defect d s| ∂phaseMeasure) ≤ |d * Dozen.B d| * (33/40) :=
  inner2 Ridge.data2 hd

theorem small3 {d : ℝ} (hd : d ∈ range) :
    (∫ s, |Solo.defect d s| ∂phaseMeasure) ≤ |d * Solo.B d| * (33/40) :=
  inner3 Ridge.data3 hd

def Exterior2 := ∀ d ∈ outer,
  (∫ s, |Dozen.defect d s| ∂phaseMeasure) ≤ |d * Dozen.B d| * (107/125)
def Exterior3 := ∀ d ∈ outer,
  (∫ s, |Solo.defect d s| ∂phaseMeasure) ≤ |d * Solo.B d| * (17/20)

theorem two (h : Exterior2) : Dozen.Bound := by
  intro d hd
  rcases le_or_gt d ((2:ℝ)^(-32:ℤ)) with hx|hx
  · exact (small2 ⟨hd.1,hx⟩).trans (mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _))
  exact h d ⟨hx,hd.2⟩

theorem three (h : Exterior3) : Solo.Bound := by
  intro d hd
  rcases le_or_gt d ((2:ℝ)^(-32:ℤ)) with hx|hx
  · exact (small3 ⟨hd.1,hx⟩).trans (mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _))
  exact h d ⟨hx,hd.2⟩

def Tests2 := ∀ d ∈ outer, ∃ r p a b,
  Clip.Bounds 2 Scalar.old (Fold.mix2 d) d (423/500) r p a b

def Tests3 := ∀ d ∈ outer, ∃ r p a b,
  Clip.Bounds 3 Solo.F (Fold.mix3 d) d (21/25) r p a b

theorem outer_phase {d : ℝ} (hd : d ∈ outer) : d ∈ Ioc 0 Real.pi :=
  ⟨lt_trans (by positivity) hd.1,hd.2⟩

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
end Span

theorem strict_all_of_span (hr : Dozen.Trace) (hb : Span.Exterior2)
    (ht : Ridge.Trace3) (hz : Span.Exterior3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_four_bounds hr (Span.two hb) ht (Span.three hz) m hm

theorem strict_all_of_span_tests (hr : Dozen.Trace) (hb : Span.Tests2)
    (ht : Ridge.Trace3) (hz : Span.Tests3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_span hr (Span.tests2 hb) ht (Span.tests3 ht hz) m hm

#check strict_ge_four
#check strict_all_of_span
#check strict_all_of_span_tests
#check Span.active
#check Span.mixed_bound
#check Span.front_price
#check Span.direct_bound
#check Span.mass2
#check Span.mass3
#check Span.small2
#check Span.small3
#print Span.range
#print Span.outer
#print Span.Exterior2
#print Span.Exterior3
#print Span.Tests2
#print Span.Tests3
#print Dozen.Trace
#print Ridge.Trace3
#print axioms Span.small2
#print axioms Span.small3
#print axioms strict_ge_four
#print axioms strict_all_of_span
#print axioms strict_all_of_span_tests

end VortexM2
