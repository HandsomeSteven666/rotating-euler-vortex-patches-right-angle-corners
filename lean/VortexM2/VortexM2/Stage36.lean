import VortexM2.Stage35
import VortexM2.FoldBridge
import VortexM2.FoldFactors

open Set
namespace VortexM2
namespace Fold

abbrev Two := Clip.Rows 2 Scalar.old mix2 (423/500)
abbrev Three := Clip.Rows 3 Solo.F mix3 (21/25)

theorem two (h : Two) : Dozen.Bound := by
  intro d hd
  have he := apply_gap Ridge.data2 hd (Clip.source2 d hd)
    (by constructor <;> norm_num : (423/500:ℝ) ∈ Icc 0 1)
    (combined2 Ridge.data2 Crest.lower2 d) (h d hd)
  rw [show (423/500:ℝ)+1/100 = 107/125 by norm_num] at he
  exact he

theorem three (ht : Ridge.Trace3) (h : Three) : Solo.Bound := by
  have hh : Margin.Center := ⟨fun d hd => (Crest.lower3 d hd).trans (le_abs_self _),ht⟩
  intro d hd
  have he := apply_gap Ridge.data3 hd (Clip.source3 d hd)
    (by constructor <;> norm_num : (21/25:ℝ) ∈ Icc 0 1)
    (combined3 Ridge.data3 (Margin.estimates hh) hd.1) (h d hd)
  have hx : Solo.defect d = Clip.exactRow 3 Solo.F (Clip.single d) d := by
    funext s
    rw [Solo.defect,Clip.exactRow,Clip.single,mul_assoc (d*Solo.B d)]
  rw [hx]
  rw [show (21/25:ℝ)+1/100 = 17/20 by norm_num] at he
  exact he

end Fold

theorem strict_all_of_folded_rows (hr : Dozen.Trace) (hb : Fold.Two)
    (ht : Ridge.Trace3) (hz : Fold.Three) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_four_bounds hr (Fold.two hb) ht (Fold.three ht hz) m hm

#check strict_ge_four
#check strict_all_of_four_bounds
#check strict_all_of_folded_rows
#check Fold.area_gap
#check Fold.shifted_bound
#check Fold.common
#check Fold.combined2
#check Fold.combined3
#check Fold.two
#check Fold.three
#print Fold.width
#print Fold.approx
#print Fold.q2
#print Fold.q3
#print Fold.Two
#print Fold.Three
#print Clip.Rows
#print Clip.Bounds
#print Dozen.Trace
#print Ridge.Trace3
#print axioms Fold.two
#print axioms Fold.three
#print axioms strict_ge_four
#print axioms strict_all_of_folded_rows

end VortexM2
