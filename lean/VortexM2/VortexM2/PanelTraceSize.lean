import VortexM2.PanelTraceLift

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

variable {α : ℤ}

theorem tube_abs (hd : d ∈ Ioc 0 Real.pi) (hz : ‖Z-d‖ ≤ tube d) :
    d/2 ≤ ‖Z‖ ∧ ‖Z‖ ≤ 5 ∧ ‖2*(Real.pi:ℂ)-Z‖ ≤ 13 ∧ |Z.im| ≤ 1 := by
  have hh := hz.trans (tube_small hd.1).le
  have hu := abs_le.mp (abs_norm_sub_norm_le Z (d:ℂ))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd.1] at hu
  have hi := (Complex.abs_im_le_norm _).trans hh
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
  have he := norm_sub_le (2*(Real.pi:ℂ)) Z
  rw [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos] at he
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hd.1,hd.2,he,hu.1,hu.2,hh,hi,Real.pi_lt_four]

theorem base_holo (h : AnalyticAt ℂ (Atlas.graph A) Z) (m : ℕ) :
    AnalyticAt ℂ (baseRadius A m) Z := by
  unfold baseRadius
  simp only [div_eq_mul_inv]
  exact (h.mul analyticAt_const).neg.cexp

theorem reference_bound (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3)
    (hy : ‖Atlas.graph A Z‖ ≤ 4) : ‖reference A m F Z‖ ≤ 2^15 := by
  have hu : ‖(origin m F:ℂ)‖ ≤ 672 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact origin_bound hm.2 hg
  have hv : ‖(PanelTrace.slope m F:ℂ)‖ ≤ 280 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact slope_bound hm.1 hg
  have hh : ‖1-baseRadius A m Z^2‖ ≤ 82 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_pow]
    have hb : ‖baseRadius A m Z‖ ≤ 9 := radial_bound hm.1 hy
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hb 2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_ofNat]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num))
    (mul_le_mul hh hv (norm_nonneg _) (by norm_num))).trans (by norm_num)

end
end VortexM2.PanelTrace
