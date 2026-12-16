import VortexM2.PanelTraceSize

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

variable {α : ℤ}

theorem lift_holo (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (hz : ‖Z-d‖ < tube d) (α : ℤ) :
    AnalyticAt ℂ (liftValue A m F α) Z := by
  have hh := (upper_graph ht hg hd (hz.trans (tube_small hd.1))).1
  have hr : AnalyticAt ℂ (reference A m F) Z :=
    analyticAt_const.add ((analyticAt_const.sub ((base_holo hh m).pow 2)).mul analyticAt_const)
  have hv := vertical_holo hh m
  have hl := cArm_holo ht hg hm hd (Or.inl rfl) hz
  have hu := cArm_holo ht hg hm hd (Or.inr rfl) hz
  have hn : Z ≠ 0 := norm_pos_iff.mp ((half_pos hd.1).trans_le (tube_abs hd hz.le).1)
  have hi : AnalyticAt ℂ (numerator A m F α) Z :=
    (analyticAt_const.mul (((analyticAt_id.mul hl).add
      ((analyticAt_const.sub analyticAt_id).mul hu)).sub hr)).sub
      ((analyticAt_const.mul (hv.pow 2)).mul analyticAt_const)
  exact hi.div (analyticAt_id.pow 2) (pow_ne_zero _ hn)

theorem numerator_bound (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (hz : ‖Z-d‖ ≤ tube d)
    (ha : |areaMean m F-target m α| ≤ slack) : ‖numerator A m F α Z‖ ≤ 2^36 := by
  have hy := (upper_graph ht hg hd (hz.trans_lt (tube_small hd.1))).2.1
  obtain ⟨_,h1,h2,h3⟩ := tube_abs hd hz
  have hu : ‖(m:ℂ)‖ ≤ 3 := by rw [Complex.norm_natCast];exact_mod_cast hm.2
  have hl := cArm_bound ht hg hm hd (Or.inl rfl) hz
  have hr := cArm_bound ht hg hm hd (Or.inr rfl) hz
  have hb := reference_bound hg hm hy
  have hv := vertical_bound hm.1 h3 hy
  have he : ‖((areaMean m F-target m α:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact ha.trans (by norm_num [slack])
  have hc : ‖Z*cArm A m 0 Z + (2*(Real.pi:ℂ)-Z)*cArm A m (2*Real.pi) Z - reference A m F Z‖ ≤
      5*2^29 + 13*2^29 + 2^15 := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hb)
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul h1 hl (norm_nonneg _) (by norm_num))
      (mul_le_mul h2 hr (norm_nonneg _) (by norm_num))
  unfold numerator
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul ((_ : ℂ)^2*_ : ℂ),norm_mul ((_ : ℂ)^2),norm_pow,norm_pow]
  calc
    _ ≤ (3:ℝ)*(5*2^29+13*2^29+2^15) + 3^2*27^2*1 := by gcongr
    _ ≤ _ := by norm_num

end
end VortexM2.PanelTrace
