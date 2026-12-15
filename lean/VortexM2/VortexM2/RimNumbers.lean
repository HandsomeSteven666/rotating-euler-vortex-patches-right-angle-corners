import VortexM2.FourthStrips

open Set MeasureTheory Filter
namespace VortexM2.Rim
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (logs)

theorem exp1 : Real.exp (1/5) ∈ Icc (1221/1000) (1222/1000) := by
  simpa using Arch.exp_bounds (arg := 1/5) (l := 1221/1000) (h := 1222/1000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem exp2 : Real.exp (2/5) ∈ Icc (1491/1000) (1492/1000) := by
  simpa using Arch.exp_bounds (arg := 2/5) (l := 1491/1000) (h := 1492/1000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem exp3 : Real.exp (2/3) ∈ Icc (1947/1000) (1948/1000) := by
  simpa using Arch.exp_bounds (arg := 2/3) (l := 1947/1000) (h := 1948/1000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem exp4 : Real.exp (4/3) ∈ Icc (3793/1000) (3794/1000) := by
  simpa using Arch.exp_bounds (arg := 4/3) (l := 3793/1000) (h := 3794/1000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem exp5 : Real.exp (12/5) ∈ Icc (11023/1000) (11024/1000) := by
  simpa using Arch.exp_bounds (arg := 12/5) (l := 11023/1000) (h := 11024/1000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem exp6 : Real.exp (8/15) ∈ Icc (1704/1000) (1705/1000) := by
  simpa using Arch.exp_bounds (arg := 8/15) (l := 1704/1000) (h := 1705/1000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cosh_bounds (ha : 0 < a) (he : Real.exp x ∈ Icc a b) :
    Real.cosh x ∈ Icc ((a+1/b)/2) ((b+1/a)/2) ∧
    Real.sinh x ∈ Icc ((a-1/a)/2) ((b-1/b)/2) := by
  have hl := one_div_le_one_div_of_le (Real.exp_pos _) he.2
  have hh := one_div_le_one_div_of_le ha he.1
  rw [Real.cosh_eq,Real.sinh_eq,Real.exp_neg,← one_div]
  constructor <;> constructor <;> linarith only [hl,hh,he.1,he.2]

end
end VortexM2.Rim
