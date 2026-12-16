import VortexM2.BoundaryLogResidual
import VortexM2.OrbitReduce

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

def harmonic (m : ℕ) (s : ℝ) :=
  ∑ k ∈ Finset.range m, ((polarUnit (Orbit.angle m k s))^2).re

theorem harmonic_high (hm : 2 < m) (s : ℝ) : harmonic m s = 0 := by
  have hr : IsPrimitiveRoot (Primitive.root m) m :=
    Complex.isPrimitiveRoot_exp _ (by omega)
  have hn : (Primitive.root m)^2 ≠ 1 :=
    fun h => (not_le.mpr hm) (Nat.le_of_dvd (by decide) ((hr.pow_eq_one_iff_dvd 2).mp h))
  have hsum : ∑ k ∈ Finset.range m, ((Primitive.root m)^2)^k = 0 := by
    refine eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero_of_ne hn.symm) ?_
    rw [mul_neg_geom_sum,← pow_mul,Nat.mul_comm,pow_mul,hr.pow_eq_one,one_pow,sub_self]
  unfold harmonic
  simp_rw [← Orbit.center_eq,Primitive.center,mul_pow,← pow_mul, Nat.mul_comm _ 2,pow_mul]
  rw [← Complex.re_sum,← Finset.sum_mul,hsum,zero_mul,Complex.zero_re]

theorem harmonic_low (s : ℝ) : harmonic 2 s = 2*Real.cos s := by
  simp only [harmonic,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    polarUnit_pow, Orbit.angle,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,mul_zero,mul_one]
  simp only [polarUnit]
  rw [show 2*(s/2)=s by ring,show 2*((2*Real.pi+s)/2)=s+2*Real.pi by ring,
    Real.cos_add_two_pi,two_mul]

theorem harmonic_zero (hm : 2 ≤ m) : Vanishes (harmonic m) := by
  rcases hm.eq_or_lt with h | h
  · subst m
    have hh : Vanishes Real.cos := by
      refine vanish (Real.continuous_cos.intervalIntegrable _ _) ?_
      simpa only [Nat.cast_one,one_mul,if_neg Nat.one_ne_zero] using int_cos_nat_mul 1
    exact (hh.scale 2).replace (fun s _ => (harmonic_low s).symm)
  · have hh : Vanishes (fun _ => 0) := ⟨integrable_zero _ _ _,integral_zero _ _⟩
    exact hh.replace (fun s _ => (harmonic_high h s).symm)

end
end VortexM2.BoundaryLog
