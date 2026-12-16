import VortexM2.BoundaryLogSplit

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

theorem combine_eq {f v : ℕ → ℝ} (g : ℝ) (u : ℂ) (n : ℕ)
    (he : ∀ j, j ≤ n+1 → f j = v j) : combine g u f n = combine g u v n := by
  induction n with
  | zero => rw [combine,combine,he 1 (by decide)]
  | succ n ih =>
    rw [combine,combine,ih (fun j hj => he j (by omega)),he n (by omega),
      he (n+1) (by omega),he (n+2) (by omega)]

theorem moment_end (m : ℕ) (F : ℝ → ℝ) (hh : Real.pi ≤ h) (j : ℕ) :
    moment m F h j = 0 := by
  have he : Ioi h ∩ Ioc 0 Real.pi = ∅ := by
    ext s
    change (h < s ∧ 0 < s ∧ s ≤ Real.pi) ↔ False
    rw [iff_false]
    exact fun hs => (not_lt.mpr (hs.2.2.trans hh)) hs.1
  rw [moment,phaseMeasure,Measure.restrict_restrict measurableSet_Ioi,he]
  simp

theorem long_end (m n : ℕ) (F : ℝ → ℝ) (hh : Real.pi ≤ 96*d) : long m n F d = 0 := by
  have he : ∀ i, combine (width m (96*d)) (mfoldPolarPoint m d (F d)) (moment m F (96*d)) i = 0 := by
    intro i
    induction i with
    | zero => rw [combine,moment_end m F hh,mul_zero]
    | succ i ih => simp only [combine,ih,moment_end m F hh,mul_zero,add_zero]
  rw [long,he,mul_zero]

end
end VortexM2.BoundaryLog
