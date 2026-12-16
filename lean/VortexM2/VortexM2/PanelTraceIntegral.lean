import VortexM2.PanelTraceFieldMeas

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open Metric

def cArm (A : Wall.Poly) (m : ℕ) (a : ℝ) (Z : ℂ) :=
  ∫ x in Ioo (0:ℝ) 1, field A m a Z x

theorem cArm_holo (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (ha : a = 0 ∨ a = 2*Real.pi)
    (hz : ‖Z-d‖ < tube d) : AnalyticAt ℂ (cArm A m a) Z := by
  refine average_holo (μ:=volume.restrict (Ioo (0:ℝ) 1)) (field_meas A m a)
    (by positivity : (0:ℝ) < 2^29) ?_ (show Z ∈ ball (d:ℂ) (tube d) by rwa [mem_ball,dist_eq_norm])
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with x hx
  intro W hw
  rw [mem_ball,dist_eq_norm] at hw
  exact field_bound ⟨ha,hx,hd⟩ ht hg hm hw.le

theorem field_ae (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (ha : a = 0 ∨ a = 2*Real.pi)
    (hz : ‖Z-d‖ ≤ tube d) :
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), ‖field A m a Z x‖ ≤ 2^29 := by
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with x hx
  exact (field_bound ⟨ha,hx,hd⟩ ht hg hm hz).2

theorem cArm_bound (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (ha : a = 0 ∨ a = 2*Real.pi)
    (hz : ‖Z-d‖ ≤ tube d) : ‖cArm A m a Z‖ ≤ 2^29 := by
  refine (norm_integral_le_of_norm_le (integrable_const _) (field_ae ht hg hm hd ha hz)).trans_eq ?_
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul]

theorem cArm_real (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (ha : a = 0 ∨ a = 2*Real.pi) :
    (cArm A m a d).re = arm m F d (F d) a := by
  have h0 : ‖(d:ℂ)-d‖ ≤ tube d := by rw [sub_self,norm_zero];exact (tube_pos hd.1).le
  have hi : IntegrableOn (field A m a d) (Ioo (0:ℝ) 1) volume :=
    (integrable_const _).mono' (field_meas A m a d).aestronglyMeasurable (field_ae ht hg hm hd ha h0)
  rw [cArm,arm,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with x hx
  exact field_real ⟨ha,hx,hd⟩ ht hg (le_trans (by decide : 1 ≤ 2) hm.1)

end
end VortexM2.PanelTrace
