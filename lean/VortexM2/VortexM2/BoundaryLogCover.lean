import VortexM2.BoundaryLogCircle

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

theorem cover (hm : 1 ≤ m) (hF : Continuous F) :
    (∫ s in (0:ℝ)..2*Real.pi, ∑ k ∈ Finset.range m, F (Orbit.angle m k s)) =
      m*(∫ x in (0:ℝ)..2*Real.pi, F x) := by
  let z := fun i : ℕ => 2*Real.pi*i/m
  have hp : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hi (k : ℕ) : Continuous (fun s => F (Orbit.angle m k s)) :=
    hF.comp (show Continuous (Orbit.angle m k) by unfold Orbit.angle;fun_prop)
  have he (k : ℕ) :
      (∫ s in (0:ℝ)..2*Real.pi, F (Orbit.angle m k s)) =
        m*(∫ x in z k..z (k+1), F x) := by
    have ha (s : ℝ) : Orbit.angle m k s = z k + s/m := by rw [Orbit.angle,add_div]
    simp_rw [ha]
    rw [intervalIntegral.integral_comp_add_div F hp,smul_eq_mul,zero_div,add_zero]
    have hb : z k + 2*Real.pi/m = z (k+1) := by unfold z;push_cast;ring
    rw [hb]
  rw [intervalIntegral.integral_finset_sum (fun k _ => (hi k).intervalIntegrable _ _)]
  simp_rw [he]
  rw [← Finset.mul_sum,intervalIntegral.sum_integral_adjacent_intervals
    (a:=z) (f:=F) (fun _ _ => hF.intervalIntegrable _ _)]
  simp [z,mul_div_cancel_right₀ _ hp]

end
end VortexM2.BoundaryLog
