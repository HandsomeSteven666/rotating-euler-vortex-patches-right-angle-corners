import VortexM2.BoundaryLogWing
import VortexM2.BoundaryLogEqual

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

variable {P : ℝ → ℝ}

def price (m n : ℕ) : ℝ := 864*m*(1/4:ℝ)^n

def truncated (m n : ℕ) (F : ℝ → ℝ) (d s : ℝ) :=
  ((m:ℝ)/d^2)*∑ k ∈ Finset.range m, combined n (mfoldPolarPoint m d (F d))
    (polarUnit (Orbit.angle m k s)) (rad m (F s))

def cut (m n : ℕ) (F : ℝ → ℝ) (d s : ℝ) :=
  if 96*d < s then truncated m n F d s else balancedDensity m F d s

theorem pointwise (hm : 1 ≤ m) (hf : Bridge.Frame P F y)
    (hd : d ∈ Ioc 0 Real.pi) (hs : s ∈ Ioc 0 Real.pi) (hfar : 96*d ≤ s) (n : ℕ) :
    |balancedDensity m F d s-truncated m n F d s| ≤ price m n * s⁻¹ := by
  have h0 := hd.1
  have ht := (hf.cap d hd).1
  have hu := step_le m h0.le ht (hf.cap d hd).2.2
  have hr : rad m (F s) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,(le_abs_self _).trans (radius m (hf.cap s hs).1)⟩
  rw [balancedDensity,balance,truncated,← mul_sub,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (m:ℝ)/d^2),← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun k _ => both hm hs hfar hu (motion_le m d ht) hr k n))
    (by positivity)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,price]
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1 := hs.1
  exact le_of_eq (by field_simp;ring)

theorem trunc_meas (hf : Measurable F) (m n : ℕ) (d : ℝ) :
    Measurable (truncated m n F d) := by
  unfold truncated
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro k _
  have hc : Measurable (fun s => polarUnit (Orbit.angle m k s)) :=
    polarUnit_continuous.measurable.comp (show Continuous (Orbit.angle m k) by
      unfold Orbit.angle; fun_prop).measurable
  have hr : Measurable (fun s => (rad m (F s):ℂ)) := by unfold Primitive.rad;fun_prop
  unfold combined series ratio Complex.logTaylor
  dsimp only
  fun_prop

end
end VortexM2.BoundaryLog
