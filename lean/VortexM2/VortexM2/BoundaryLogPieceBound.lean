import VortexM2.BoundaryLogCloseGap

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

theorem sum_bound (hr : r ∈ Icc (0:ℝ) 1) (hc : ‖c‖ ≤ 1) : ‖(r:ℂ)+c‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1]
  linarith only [hr.2,hc]

theorem piece_bound (he : 0 < e) (hr : r ∈ Icc (0:ℝ) 1) (hc : ‖c‖ = 1)
    (hu : ‖u‖ ≤ 1) (hv : ‖1-u‖ ≤ 6*e) (hb : -10*e ≤ ((r:ℂ)-c).re)
    (hz : 0 < ‖(r:ℂ)-c‖) (hl : 1 ≤ R) (hg : 32*e ≤ 64*R*‖(r:ℂ)-c‖) :
    ‖piece u c r‖ ≤ 1024*e*(1+Real.log R) := by
  have hv' : ‖(1-u)*c‖ ≤ 6*e := by rwa [norm_mul,hc,mul_one]
  have hx := close_gap he hv' hb hz hl hg
  rw [show (r:ℂ)-c+(1-u)*c = (r:ℂ)-u*c by ring] at hx
  have ha := sum_bound hr (show ‖u*c‖ ≤ 1 by rwa [norm_mul,hc,mul_one])
  rw [piece,sq_sub_sq,delta,mul_assoc ((r:ℂ)+u*c)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul ((1-u)*c)]
  refine (add_le_add (mul_le_mul ha hx (by positivity) (by norm_num))
    (mul_le_mul hv' (sum_bound hr hc.le) (norm_nonneg _) (by positivity))).trans ?_
  linarith only [he,mul_nonneg he.le (Real.log_nonneg hl)]

theorem piece_site (hm : 1 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (h : s ≤ 2*d)
    (hy : y ∈ Icc 0 (5*s)) (k : ℕ) (hu : ‖u‖ ≤ 1) (hv : ‖1-u‖ ≤ 6*d/m) :
    ‖piece u (polarUnit (Orbit.angle m k s)) (rad m y)‖ ≤
      1024*(d/m)*(1+Real.log (2*d/s)) := by
  obtain ⟨hb,hz,hg⟩ := close_ray hm hs h hy k
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd : 0 < d := by linarith only [hs.1,h]
  rw [mul_div_assoc] at hv
  exact piece_bound (div_pos hd hp)
    ⟨(Real.exp_pos _).le,(le_abs_self _).trans (radius m hy.1)⟩ (polarUnit_norm _) hu hv hb hz
      ((one_le_div hs.1).mpr h) hg

end
end VortexM2.BoundaryLog
