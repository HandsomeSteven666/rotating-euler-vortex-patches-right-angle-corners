import VortexM2.BoundaryLogMotion
import VortexM2.BoundaryLogHarmonic

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

def balance (m : ℕ) (d t s r : ℝ) :=
  ∑ k ∈ Finset.range m, paired (mfoldPolarPoint m d t) (polarUnit (Orbit.angle m k s)) r

theorem subtract (hm : 2 ≤ m) (d t s r : ℝ) :
    -trace m d t s r =
      balance m d t s r + 2*(1-(mfoldPolarPoint m d t).re)*harmonic m s := by
  rw [trace,show ∀ a b c : ℝ, -(2*a-b-c) = c+b-2*a by intros;ring]
  unfold sweep balance
  simp_rw [Orbit.center_eq,shifted,reversed]
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  simp_rw [unpack _ _ _ (motion_weight m d t)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  have hz : ∑ k ∈ Finset.range m, (polarUnit (Orbit.angle m k s)).re = 0 :=
    Orbit.horizontal hm s
  rw [hz,mul_zero,zero_add]
  rfl

def balancedDensity (m : ℕ) (F : ℝ → ℝ) (d s : ℝ) :=
  ((m:ℝ)/d^2)*balance m d (F d) s (rad m (F s))

theorem correction (hm : 2 ≤ m) (F : ℝ → ℝ) (d : ℝ) :
    Vanishes (fun s => density m F d s - balancedDensity m F d s) := by
  refine ((harmonic_zero hm).scale ((m:ℝ)/d^2 * (2*(1-(mfoldPolarPoint m d (F d)).re)))).replace ?_
  intro s _
  rw [density,balancedDensity,neg_mul,← mul_neg,subtract hm]
  ring

end
end VortexM2.BoundaryLog
