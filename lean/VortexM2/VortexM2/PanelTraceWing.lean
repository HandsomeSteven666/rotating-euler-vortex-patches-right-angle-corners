import VortexM2.PanelTraceEighth

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

variable {u : ℂ}

theorem wing8 (hm : 1 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (hfar : 96*d ≤ s)
    (hu : ‖1-u‖ ≤ 3*d/m) (hv : ‖u‖ ≤ 1) (hr : r ∈ Icc (0:ℝ) 1) (k n : ℕ) :
    let c := polarUnit (Orbit.angle m k s)
    ‖piece u c r-series n u c r‖ ≤ 108*d^2/(m*s)*(1/8:ℝ)^n := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h0 := hs.1
  have hd : 0 ≤ d := by
    have ht := (le_div_iff₀ hp).mp ((norm_nonneg _).trans hu)
    linarith only [ht]
  have h := small_of_far hm hs hfar (u:=u) (le_trans hu (div_le_div_of_nonneg_right (by linarith only [hd]) hp.le)) k hr.1
  have he := separation hm hs k hr.1
  have hx : ‖ratio u (polarUnit (Orbit.angle m k s)) r‖ ≤ 1/8 := by
    rw [ratio,norm_div,norm_mul,polarUnit_norm,mul_one,
      div_le_iff₀ ((div_pos h0 (by positivity)).trans_le he)]
    have hh : 3*d/m ≤ 1/8*(s/(4*m)) := by
      refine (div_le_div_of_nonneg_right (by linarith only [hfar] : 3*d ≤ s/32) hp.le).trans_eq ?_
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    exact hu.trans (hh.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
  refine (piece_eighth h (polarUnit_norm _) hv hr hx n).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    (by norm_num : (0:ℝ) ≤ 3)) (by positivity) (separation hm hs k hr.1)).trans ?_
  exact le_of_eq (by field_simp;ring)

theorem both8 (hm : 1 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (hfar : 96*d ≤ s)
    (hu : ‖1-u‖ ≤ 3*d/m) (hv : ‖u‖ ≤ 1) (hr : r ∈ Icc (0:ℝ) 1) (k n : ℕ) :
    let c := polarUnit (Orbit.angle m k s)
    |paired u c r-combined n u c r| ≤ 216*d^2/(m*s)*(1/8:ℝ)^n := by
  intro c
  have hu' : ‖1-conj u‖ ≤ 3*d/m := by
    rw [← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj]
    exact hu
  have hv' : ‖conj u‖ ≤ 1 := by rwa [Complex.norm_conj]
  rw [paired,combined,← Complex.sub_re,add_sub_add_right_eq_sub,add_sub_add_comm]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  exact (add_le_add (wing8 hm hs hfar hu hv hr k n)
    (wing8 hm hs hfar hu' hv' hr k n)).trans_eq (by ring)

end
end VortexM2.PanelTrace
