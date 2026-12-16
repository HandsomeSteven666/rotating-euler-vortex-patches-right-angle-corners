import VortexM2.TangentLimit
import VortexM2.TangentRay

open Set MeasureTheory Filter
namespace VortexM2.Tangent
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Primitive (rad)

open Complex (exp log)

def half (m : ℕ) (s x y t : ℝ) := flat (ray m 0 y) (ray m x t) (ray m s 0)

theorem branch (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (hl : d ≤ 1/2^108)
    (hf : 1/2^300 ≤ d/2^100) (hs : s ∈ Ioc 0 (96*d)) (hx : |x| ∈ Icc (pad d) (97*d))
    (hy : y ∈ Icc 0 (5*s)) (ht : t ∈ Icc 0 (5*d))
    (hu : ‖u‖ ≤ 1) (hC : Primitive.center m 0 x t = u*polarUnit (Orbit.angle m 0 s))
    (h₁ : Clear (d/2^100) ((rad m y:ℂ)-polarUnit (Orbit.angle m 0 s)))
    (h₂ : Clear (d/2^100) ((rad m y:ℂ)-u*polarUnit (Orbit.angle m 0 s))) :
    ‖piece u (polarUnit (Orbit.angle m 0 s)) (rad m y)-half m s x y t‖ ≤ 2^31*d^2 := by
  have hA := vertical m y
  have hB := radial m s
  have hU := (at_ray m x t).trans hC
  have hr : ‖(rad m y:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact BoundaryLog.radius m hy.1
  have hc := (polarUnit_norm (Orbit.angle m 0 s)).le
  have hu' : ‖u*polarUnit (Orbit.angle m 0 s)‖ ≤ 1 := by
    rw [norm_mul,polarUnit_norm,mul_one];exact hu
  have ha := size hm.1 0 hy.1
  rw [abs_zero] at ha
  have hb := size hm.1 s le_rfl
  rw [abs_of_pos hs.1] at hb
  have ho : ‖ray m 0 y‖ ≤ 5*s := by linarith only [ha,hy.2,hs.1]
  have hq : ‖ray m s 0‖ ≤ 5*s := by linarith only [hb,hs.1]
  rw [turn_piece hA hB hU,half]
  refine compare hd.1 hl (by linarith only [ho,hs.2,hd.1])
    (by linarith only [size hm.1 x ht.1,hx.2,ht.2,hd.1])
    (by linarith only [hq,hs.2,hd.1]) (by rwa [hA]) (by rwa [hB]) ?_ ?_ ?_
  · have hp := hx.1
    rw [pad] at hp
    exact le_trans (by linarith only [hp,hd.1]) (imag hm x t y)
  · have hj := imag hm s 0 y
    rw [abs_of_pos hs.1] at hj
    exact (small_move hs.1 (by linarith only [hl,hs.2]) ho hq hj).trans
      (by linarith only [hs.2])
  rw [step,hA,hB,hU]
  exact (norm_sub_le _ _).trans ((add_le_add (logBound hf h₂ hr hu')
    (logBound hf h₁ hr hc)).trans (by norm_num))

end
end VortexM2.Tangent
