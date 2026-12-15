import VortexM2.HolRule

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

open RootGrid
variable {G : ℝ → ℝ} {Y : ℝ} {n : ℕ}

def area (A : Poly) (a b x : ℝ) := ∫ u in a..b, field A x u

theorem interval_error (ht : Disk.audit A = true) (hg : Frame (source A) G Y)
    (hab : a ≤ b) (hr : ∀ u ∈ Icc a b, Regular u) (hn : 0 < n) (hx : x ∈ Ioc (-1:ℝ) 1) :
    |area A a b x - interp n (area A a b) x| ≤ 8*(3000*R)/2^n * (b-a) := by
  have hi (y : ℝ) (hy : y ∈ Ioc (-1:ℝ) 1) : IntervalIntegrable (field A y) volume a b := by
    have hs := (hr a ⟨le_rfl,hab⟩).mem
    have he := (hr b ⟨hab,le_rfl⟩).mem
    exact Window.part (Window.integrable hg (param_mem hy))
      ⟨(Disk.positive hs).le,hs.2⟩ ⟨(Disk.positive he).le,he.2⟩
  obtain ⟨hj,he⟩ := exchange hi n x
  unfold area
  rw [← he,← intervalIntegral.integral_sub (hi _ hx) hj,← Real.norm_eq_abs,
    ← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  rw [uIoc_of_le hab] at hu
  rw [Real.norm_eq_abs]
  exact column_error ht (hr u (Ioc_subset_Icc_self hu)) hn (Ioc_subset_Icc_self hx)

theorem left (hu : u ∈ Icc Window.gap (1-Window.gap)) : Regular u := by
  refine ⟨⟨hu.1,hu.2.trans (by norm_num [Window.gap,R])⟩,?_⟩
  exact le_trans (by linarith only [hu.2] : Window.gap ≤ -(u-1)) (neg_le_abs _)

theorem right (hu : u ∈ Icc (1+Window.gap) R) : Regular u := by
  refine ⟨⟨(by linarith only [hu.1]),hu.2⟩,?_⟩
  exact le_trans (by linarith only [hu.1] : Window.gap ≤ u-1) (le_abs_self _)

def localTerm (A : Poly) (x : ℝ) := Window.middle (field A x)

theorem local_eq (hg : Frame (source A) G Y) (hx : x ∈ Ioc (-1:ℝ) 1) :
    (∫ t in (1:ℝ)..2, Window.samples (source A) (param x) t) = localTerm A x :=
  (Window.assembled (Window.integrable hg (param_mem hx))).2

end
end VortexM2.Hol
