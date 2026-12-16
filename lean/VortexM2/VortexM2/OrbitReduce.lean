import VortexM2.OrbitEdge

open Set MeasureTheory Filter
namespace VortexM2.Orbit
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m k n j : ℕ}

open Primitive (rad)

def main (a b r : ℝ) :=
  (2*a^2-1) * (Real.log (gap a r) - Real.log (2*(1-a))) + 4*a*b*turn a b r

def bulk (m : ℕ) (s r : ℝ) :=
  ∑ k ∈ Finset.range m, main (Real.cos (angle m k s)) (Real.sin (angle m k s)) r

theorem horizontal (hm : 2 ≤ m) (s : ℝ) :
    ∑ k ∈ Finset.range m, Real.cos (angle m k s) = 0 := by
  have hr : IsPrimitiveRoot (Primitive.root m) m :=
    Complex.isPrimitiveRoot_exp _ (by omega)
  have hz : ∑ k ∈ Finset.range m, Primitive.center m k s 0 = 0 := by
    unfold Primitive.center
    rw [← Finset.sum_mul,hr.geom_sum_eq_zero hm,zero_mul]
  have he := congrArg Complex.re hz
  simp only [Complex.re_sum,center_eq,polarUnit,Complex.zero_re] at he
  exact he

theorem reduce (hu : a^2+b^2 = 1) (r : ℝ) :
    term a b r = main a b r + 2*a*(r-1) := by
  have he : b^2+(r-a)^2 = gap a r := by unfold gap; linarith only [hu]
  rw [term,he,show a^2-b^2 = 2*a^2-1 by linarith only [hu],main]
  ring

theorem area_eq (hm : 2 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (F : ℝ → ℝ) :
    Moments.area m F s = bulk m s (rad m (F s)) := by
  rw [area (by omega : 1 ≤ m) hs,flux]
  unfold effect
  simp_rw [reduce (Real.cos_sq_add_sin_sq _)]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,horizontal hm,
    mul_zero,zero_mul,add_zero]
  rfl

end
end VortexM2.Orbit
