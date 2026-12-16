import VortexM2.PanelTraceWing

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

def factor (n : ℕ) := 1/4*(1/2:ℝ)^n

theorem point8 (hm : 1 ≤ m) (hf : Bridge.Frame P F y)
    (hd : d ∈ Ioc 0 Real.pi) (ht2 : F d ≤ 2*d) (hs : s ∈ Ioc 0 Real.pi) (hfar : 96*d ≤ s) (n : ℕ) :
    |balancedDensity m F d s-truncated m n F d s| ≤ factor n * (price m n * s⁻¹) := by
  have h0 := hd.1
  have ht := (hf.cap d hd).1
  have hu := graph_step m h0.le ht ht2
  have hr : rad m (F s) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,(le_abs_self _).trans (BoundaryLog.radius m (hf.cap s hs).1)⟩
  rw [balancedDensity,BoundaryLog.balance,truncated,← mul_sub,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (m:ℝ)/d^2),← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun k _ => both8 hm hs hfar hu (motion_le m d ht) hr k n))
    (by positivity)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,price,factor]
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1 := hs.1
  rw [show (1/8:ℝ)^n = (1/2)^n * (1/4)^n by rw [← mul_pow];norm_num]
  exact le_of_eq (by field_simp;ring)

theorem integral8 (hm : 2 ≤ m) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi)
    (ht : F d ≤ 2*d) (n : ℕ) :
    |Primitive.total m F d - approximation m n F d| ≤
      factor n * (price m n * Real.log (Real.pi/d)) := by
  obtain ⟨hi,he⟩ := balanced_eq hm hf hd
  have hj := (integral_bound hm hf hd n).1
  obtain ⟨hg,hh⟩ := cost_eq hd m n
  rw [← he,balancedResidual,approximation,← integral_sub hi hj,← Real.norm_eq_abs,← hh,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hg.const_mul (factor n))
  filter_upwards [regular_ae 0] with s hs
  rw [Real.norm_eq_abs,cut,cost]
  split
  · rename_i hl
    rw [indicator_of_mem (show s ∈ Ioc d Real.pi from
      ⟨by linarith only [hd.1,hl],hs.1.2⟩)]
    exact point8 (by omega) hf hd ht hs.1 hl.le n
  rw [sub_self,abs_zero]
  by_cases h : s ∈ Ioc d Real.pi
  · rw [indicator_of_mem h,price,factor]
    have hp := hs.1.1
    positivity
  simp [indicator,h]

end
end VortexM2.PanelTrace
