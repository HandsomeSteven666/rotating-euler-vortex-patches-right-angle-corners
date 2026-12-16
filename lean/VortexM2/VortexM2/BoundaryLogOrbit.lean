import VortexM2.BoundaryLogFunction

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

def sweep (m : ℕ) (s t x w : ℝ) :=
  ∑ k ∈ Finset.range m, value (Primitive.center m k s t) x w

def shell (m : ℕ) (s t r w : ℝ) := sweep m s t 1 w - sweep m s t r w

theorem center_sum (hm : 2 ≤ m) (s t : ℝ) :
    ∑ k ∈ Finset.range m, (Primitive.center m k s t).re = 0 := by
  have hr : IsPrimitiveRoot (Primitive.root m) m :=
    Complex.isPrimitiveRoot_exp _ (by omega)
  have hz : ∑ k ∈ Finset.range m, Primitive.center m k s t = 0 := by
    unfold Primitive.center
    rw [← Finset.sum_mul,hr.geom_sum_eq_zero hm,zero_mul]
  simpa only [Complex.re_sum,Complex.zero_re] using congrArg Complex.re hz

theorem whole (hm : 2 ≤ m) (s t y : ℝ) :
    Primitive.primitive m s t y = -(m:ℝ)*(sweep m s t (rad m y) 1 -
      m*((rad m y)^2/2) + ∑ k ∈ Finset.range m, offset (Primitive.center m k s t)) := by
  unfold Primitive.primitive Primitive.member
  simp_rw [translated]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← Finset.sum_mul,center_sum hm,zero_mul,sub_zero]
  rfl

theorem block (hm : 2 ≤ m) (s t y : ℝ) :
    Primitive.block m s t y =
      m * shell m s t (rad m y) 1 + (m:ℝ)^2/2*((rad m y)^2-1) := by
  rw [Primitive.block,whole hm,whole hm,Orbit.rad_zero,shell]
  ring

end
end VortexM2.BoundaryLog
