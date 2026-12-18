import VortexM2.BoundaryLogRemoved

open Set MeasureTheory Filter
namespace VortexM2.Crown
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate
variable {d s t a b r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u c : ℂ}

open Primitive (rad)

/-- Retain the additive constant in the close-gap estimate. The logarithm
is multiplied by 64, including when s is very close to zero. -/
theorem sharp_piece (he : 0 < e) (hr : r ∈ Icc (0:ℝ) 1) (hc : ‖c‖ = 1)
    (hu : ‖u‖ ≤ 1) (hv : ‖1-u‖ ≤ 6*e) (hb : -10*e ≤ ((r:ℂ)-c).re)
    (hz : 0 < ‖(r:ℂ)-c‖) (hl : 1 ≤ R) (hg : 32*e ≤ 64*R*‖(r:ℂ)-c‖) :
    ‖piece u c r‖ ≤ 64*e*(15+Real.log R) := by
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

theorem sharp_site (hm : 1 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (h : s ≤ 2*d)
    (hy : y ∈ Icc 0 (5*s)) (k : ℕ) (hu : ‖u‖ ≤ 1) (hv : ‖1-u‖ ≤ 6*d/m) :
    ‖piece u (polarUnit (Orbit.angle m k s)) (rad m y)‖ ≤
      64*(d/m)*(15+Real.log (2*d/s)) := by
  obtain ⟨hb,hz,hg⟩ := close_ray hm hs h hy k
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd : 0 < d := by linarith only [hs.1,h]
  rw [mul_div_assoc] at hv
  exact sharp_piece (div_pos hd hp)
    ⟨(Real.exp_pos _).le,(le_abs_self _).trans (BoundaryLog.radius m hy.1)⟩ (polarUnit_norm _) hu hv hb hz
      ((one_le_div hs.1).mpr h) hg


theorem sharp_pair (hm : 1 ≤ m) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi)
    (hs : s ∈ Ioc 0 Real.pi) (h : s ≤ 2*d) (k : ℕ) :
    |nearPair (mfoldPolarPoint m d (F d)) (polarUnit (Orbit.angle m k s)) (rad m (F s))| ≤
      128*(d/m)*(15+Real.log (2*d/s)) := by
  have ht := (hf.cap d hd).1
  have hu := motion_le m d ht
  have hv := step_le m hd.1.le ht (hf.cap d hd).2.2
  have hu' : ‖conj (mfoldPolarPoint m d (F d))‖ ≤ 1 := by rwa [Complex.norm_conj]
  have hv' : ‖1-conj (mfoldPolarPoint m d (F d))‖ ≤ 6*d/m := by
    rwa [← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj]
  have hy : F s ∈ Icc 0 (5*s) := ⟨(hf.cap s hs).1,(hf.cap s hs).2.2⟩
  rw [nearPair]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  exact (add_le_add (sharp_site hm hs h hy k hu hv)
    (sharp_site hm hs h hy k hu' hv')).trans_eq (by ring)

def cap (d s : ℝ) := 384/d*(15+Real.log (2*d)-Real.log s)

theorem sharp_bound (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi)
    (hs : s ∈ Ioc 0 Real.pi) (h : s ≤ 2*d) :
    |shortDensity m F d s| ≤ cap d s := by
  have hv : 1 ≤ m := by have := hm.1;omega
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hh : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  have hd' := hd.1
  have hg := Real.log_nonneg ((one_le_div hs.1).mpr h)
  rw [shortDensity,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)/d^2)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun k _ => sharp_pair hv hf hd hs h k)) (by positivity)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,cap,add_sub_assoc,
    ← Real.log_div (by positivity : 2*d ≠ 0) hs.1.ne']
  calc
    _ = 128*m/d*(15+Real.log (2*d/s)) := by field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith only [hh]) hd'.le) (by positivity)

end
end VortexM2.Crown
