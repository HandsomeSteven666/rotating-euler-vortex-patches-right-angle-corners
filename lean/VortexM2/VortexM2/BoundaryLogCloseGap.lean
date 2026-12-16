import VortexM2.BoundaryLogRadialGap
import VortexM2.BoundaryLogSmallGap

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

theorem close_gap (he : 0 < e) (hv : ‖v‖ ≤ 6*e) (hb : -10*e ≤ z.re)
    (hz : 0 < ‖z‖) (hr : 1 ≤ R) (hg : 32*e ≤ 64*R*‖z‖) :
    ‖z+v‖*‖Complex.log (z+v)-Complex.log z‖ ≤ 32*e*(14+Real.log R) := by
  rcases le_or_gt ‖z‖ (20*e) with h | h
  · exact local_gap he ⟨hz,by linarith only [he,h]⟩
      ((norm_add_le z v).trans (by linarith only [he,h,hv])) hr hg
  exact (log_gap he hv hb h).trans
    (by linarith only [he,mul_nonneg he.le (Real.log_nonneg hr)])

theorem close_ray (hm : 1 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (h : s ≤ 2*d)
    (hy : y ∈ Icc 0 (5*s)) (k : ℕ) :
    let c := polarUnit (Orbit.angle m k s)
    let r := rad m y
    let z := (r:ℂ)-c
    (-10:ℝ)*(d/m) ≤ z.re ∧ 0 < ‖z‖ ∧ 32*(d/m) ≤ 64*(2*d/s)*‖z‖ := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hs' := hs.1
  have hz := separation hm hs k (x:=rad m y) (Real.exp_pos _).le
  refine ⟨?_,(div_pos hs' (by positivity)).trans_le hz,?_⟩
  · simp only [Complex.sub_re,Complex.ofReal_re,Primitive.rad,polarUnit]
    have ht := div_le_div_of_nonneg_right (by linarith only [h,hy.2] : y ≤ 10*d) hp.le
    rw [mul_div_assoc] at ht
    linarith only [Real.add_one_le_exp (-(y/m)),ht,Real.cos_le_one (Orbit.angle m k s)]
  have hd : 0 < d := by linarith only [h,hs']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ 64*(2*d/s)))
  exact le_of_eq (by field_simp; ring)

end
end VortexM2.BoundaryLog
