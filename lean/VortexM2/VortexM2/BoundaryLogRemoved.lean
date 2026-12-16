import VortexM2.BoundaryLogDiagonal

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

def trimmed (m : ℕ) (F : ℝ → ℝ) (d : ℝ) :=
  (∫ s in pad d..low d, shortDensity m F d s) +
  ∫ s in high d..top d, shortDensity m F d s

theorem remove_eq (hm : 2 ≤ m) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi) :
    short m F d - trimmed m F d =
      (∫ s in (0:ℝ)..pad d, shortDensity m F d s) +
      ∫ s in low d..high d, shortDensity m F d s := by
  have ht := trim hd
  have h0 := ht.first.le
  have h1 := ht.apart.le
  have h2 := ht.left.le.trans ht.right
  have h3 := ht.inside
  have hi := short_i hm hf hd le_rfl h0 (h1.trans (h2.trans h3))
  have hj := short_i hm hf hd h0 h1 (h2.trans h3)
  have hk := short_i hm hf hd (h0.trans h1) h2 h3
  have hl := short_i hm hf hd ((h0.trans h1).trans h2) h3 le_rfl
  rw [short_interval hd,trimmed,
    ← intervalIntegral.integral_add_adjacent_intervals ((hi.trans hj).trans hk) hl,
    ← intervalIntegral.integral_add_adjacent_intervals (hi.trans hj) hk,
    ← intervalIntegral.integral_add_adjacent_intervals hi hj]
  ring

abbrev trimCost : ℝ := 1/10^18

theorem removed (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi) :
    |short m F d - trimmed m F d| ≤ trimCost := by
  rw [remove_eq hm.1 hf hd]
  exact (abs_add_le _ _).trans
    ((add_le_add (origin hm hf hd) (diagonal hm hf hd)).trans (by norm_num [trimCost]))

end
end VortexM2.BoundaryLog
