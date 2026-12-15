import VortexM2.WindowIntegral

open Set MeasureTheory Filter
namespace VortexM2.Window
noncomputable section
open Sector Bridge Primitive
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

abbrev gap : ℝ := 1/2^48

theorem gi : 0 < gap := by norm_num [gap]
theorem gs : gap ≤ 1/2 := by norm_num [gap]

def middle (F : ℝ → ℝ) :=
  (∫ u in gap..1-gap, F u) + ∫ u in 1+gap..R, F u

theorem part (hi : IntervalIntegrable F volume 0 R)
    (ha : a ∈ Icc 0 R) (hb : b ∈ Icc 0 R) : IntervalIntegrable F volume a b := by
  apply hi.mono_set
  rw [uIcc_of_le rp.le]
  exact uIcc_subset_Icc ha hb

theorem gap_error (hg : Frame P G Y) (hz : z ∈ Flat.chart) :
    |localValue P z - middle (sectionAt P z)| ≤ 3/10^12 := by
  have hi := integrable hg hz
  have h0 : (0:ℝ) ∈ Icc 0 R := ⟨le_rfl,rp.le⟩
  have hr : R ∈ Icc 0 R := ⟨rp.le,le_rfl⟩
  have hl : gap ∈ Icc 0 R := ⟨gi.le,by norm_num [gap,R]⟩
  have ha : 1-gap ∈ Icc 0 R := by constructor <;> norm_num [gap,R]
  have hb : 1+gap ∈ Icc 0 R := by constructor <;> norm_num [gap,R]
  have he : localValue P z - middle (sectionAt P z) =
      (∫ u in (0:ℝ)..gap, sectionAt P z u) + ∫ u in 1-gap..1+gap, sectionAt P z u := by
    rw [localValue,middle,← intervalIntegral.integral_add_adjacent_intervals
      (part hi h0 hl) (part hi hl hr),← intervalIntegral.integral_add_adjacent_intervals
      (part hi hl ha) (part hi ha hr),← intervalIntegral.integral_add_adjacent_intervals
      (part hi ha hb) (part hi hb hr)]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (fragment hg hz le_rfl
    (by norm_num [gap,R]) gi.le) (fragment hg hz ha.1
    (by norm_num [gap,R]) (by norm_num [gap,R]))).trans ?_)
  norm_num [gap]

end
end VortexM2.Window
