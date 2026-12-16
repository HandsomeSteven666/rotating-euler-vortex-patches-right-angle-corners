import VortexM2.PanelTraceSegments

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

theorem mean_cap (h : ∀ᵐ s ∂phaseMeasure, |F s| ≤ b) :
    |∫ s, F s ∂phaseMeasure| ≤ Real.pi*b := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const b) ?_).trans_eq ?_
  · simpa only [Real.norm_eq_abs] using h
  rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero]

theorem origin_bound (hm : m ≤ 3) (hf : Bridge.Frame P F y) : |origin m F| ≤ 672 := by
  have h : (m:ℝ) ≤ 3 := by exact_mod_cast hm
  refine le_trans (mean_cap (b:=m*56) ?_) ?_
  · filter_upwards [regular_ae 0] with s hs
    exact sweep_le m _ le_rfl ⟨(Real.exp_pos _).le,
      (le_abs_self _).trans (BoundaryLog.radius m (hf.cap s hs.1).1)⟩
  exact (mul_le_mul Real.pi_lt_four.le (mul_le_mul_of_nonneg_right h (by norm_num))
    (by positivity) (by norm_num)).trans (by norm_num)

theorem slope_bound (hm : 2 ≤ m) (hf : Bridge.Frame P F y) : |PanelTrace.slope m F| ≤ 280 := by
  have hv := column_zero (by omega : 1 ≤ m)
  have hi := Tail.base_int m hf.meas hf.cap
  have he : (fun s => column m s (rad m (F s))) =ᵐ[phaseMeasure]
      (fun s => Tail.base m s (F s) + column m s 1) :=
    (regular_ae 0).mono fun _ hs => common_eq hm hs.1 _
  rw [PanelTrace.slope,integral_congr_ae he,integral_add hi hv.1,hv.2,add_zero]
  refine le_trans (mean_cap (b:=70) ?_) (by linarith only [Real.pi_lt_four])
  filter_upwards [regular_ae 0] with s hs
  exact Tail.base_bound m hs.1 ⟨(hf.cap s hs.1).1,(hf.cap s hs.1).2.2⟩

def fixed (m : ℕ) (F : ℝ → ℝ) (d : ℝ) :=
  (m:ℝ)/d^2 * (d*arm m F d (F d) 0 +
    (2*Real.pi-d)*arm m F d (F d) (2*Real.pi) - constantTerm m F (F d))

theorem fixed_eq (hm : 2 ≤ m) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi) :
    fixed m F d = Primitive.total m F d := by
  have hv : 1 ≤ m := by omega
  have ht := (hf.cap d hd).1
  rw [fixed,← cycle_split hv hf ht hd,cycle_eq hv hf ht,
    ← subtract_eq hm hf hd,(residual_eq hm hf hd).2]

end
end VortexM2.PanelTrace
