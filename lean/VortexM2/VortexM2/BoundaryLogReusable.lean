import VortexM2.BoundaryLogEnclosure
import VortexM2.BoundaryLogGain

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

variable {P : ℝ → ℝ} {α : ℤ}

def adjusted (m n : ℕ) (F : ℝ → ℝ) (α : ℤ) (d : ℝ) :=
  (∫ s, pureDensity m n F d s ∂phaseMeasure)+gain m d (F d)*target m α

theorem split_area (hm : 2 ≤ m) (hf : Bridge.Frame P F y)
    (hd : d ∈ Ioc 0 Real.pi) (n : ℕ) :
    Integrable (pureDensity m n F d) phaseMeasure ∧
    approximation m n F d = (∫ s, pureDensity m n F d s ∂phaseMeasure)+
      gain m d (F d)*areaMean m F := by
  have hi := (integral_bound hm hf hd n).1
  obtain ⟨hj,he⟩ := full_area hm hf
  have hg := hj.const_mul (gain m d (F d)*Tail.rate m)
  have ht : cut m n F d = fun s => pureDensity m n F d s +
      (gain m d (F d)*Tail.rate m)*column m s (rad m (F s)) :=
    funext (isolate (by omega : 1 ≤ m) n F d)
  have hk : Integrable (pureDensity m n F d) phaseMeasure := by
    refine (hi.sub hg).congr (Filter.Eventually.of_forall (fun s => ?_))
    rw [Pi.sub_apply,ht]
    exact add_sub_cancel_right _ _
  refine ⟨hk,?_⟩
  rw [approximation,ht,integral_add hk hg,integral_const_mul,mul_assoc,he]

theorem adjusted_error (hm : 2 ≤ m) (hf : Bridge.Frame P F y)
    (hd : d ∈ Ioc 0 Real.pi) (n : ℕ) (ha : |areaMean m F-target m α| ≤ slack) :
    |approximation m n F d-adjusted m n F α d| ≤ gain m d (F d)*slack := by
  rw [(split_area hm hf hd n).2,adjusted,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
    abs_of_nonneg (gain_bounds (by omega : 1 ≤ m) hd.1 (hf.cap d hd).1).1]
  exact mul_le_mul_of_nonneg_left ha (gain_bounds (by omega : 1 ≤ m) hd.1 (hf.cap d hd).1).1

end
end VortexM2.BoundaryLog
