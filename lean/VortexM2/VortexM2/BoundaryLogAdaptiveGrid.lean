import VortexM2.BoundaryLogRateFits

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

def adaptive (hd : d ∈ Ioc 0 Real.pi) (ha : 1/2^300 ≤ d/2^100) : Grids d :=
  ⟨reflected (lowerGrid hd.1 (rate_fits ha).1),upperGrid hd.1 (rate_fits ha).1⟩

theorem adaptive_fits (hd : d ∈ Ioc 0 Real.pi) (ha : 1/2^300 ≤ d/2^100) :
    (adaptive hd ha).Fits :=
  ⟨lower_fits hd (rate_fits ha),upper_fits hd (rate_fits ha)⟩

theorem adaptive_count (hd : d ∈ Ioc 0 Real.pi) (ha : 1/2^300 ≤ d/2^100) :
    (adaptive hd ha).first.count + (adaptive hd ha).second.count = 245*rate d ∧
    (adaptive hd ha).first.count + (adaptive hd ha).second.count ≤ 70560 := by
  change 2*(79*rate d) + 87*rate d = 245*rate d ∧ 2*(79*rate d) + 87*rate d ≤ 70560
  have h := rate_le d
  omega

theorem adaptive_accuracy {A : Wall.Poly} (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F y) (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi)
    (ha : 1/2^300 ≤ d/2^100) :
    |short m F d - (adaptive hd ha).eval (evalDensity snapped m F d)| ≤ 1101/10^21 := by
  exact ((adaptive hd ha).accuracy ht hg hm hd ha (adaptive_fits hd ha)).trans
    (by norm_num [trimCost,ruleCost,logCost])

end
end VortexM2.BoundaryLog
