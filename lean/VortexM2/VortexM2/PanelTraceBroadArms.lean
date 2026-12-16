import VortexM2.PanelTraceBroadField

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open Metric

theorem window_abs (hd : d ∈ Ioc 0 Real.pi) (hz : ‖Z-d‖ ≤ window d) :
    d/2 ≤ ‖Z‖ ∧ ‖Z‖ ≤ 5 ∧ ‖2*(Real.pi:ℂ)-Z‖ ≤ 13 ∧ |Z.im| ≤ 1 := by
  have hh := hz.trans (window_range hd).1
  have hu := abs_le.mp (abs_norm_sub_norm_le Z (d:ℂ))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd.1] at hu
  have hi := (Complex.abs_im_le_norm _).trans hh
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
  have he := norm_sub_le (2*(Real.pi:ℂ)) Z
  rw [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos] at he
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hd.1,hd.2,he,hu.1,hu.2,hh,hi,Real.pi_lt_four]

variable (ht : Atlas.test A = true) (hb : bends A = true)
  (hg : Bridge.Frame (Hol.source A) F M)

include ht hb hg

theorem broad_arm (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (ha : a = 0 ∨ a = 2*Real.pi)
    (hz : ‖Z-d‖ < window d) : AnalyticAt ℂ (cArm A m a) Z ∧ ‖cArm A m a Z‖ ≤ 2^29 := by
  have hv : Z ∈ ball (d:ℂ) (window d) := by rwa [mem_ball,dist_eq_norm]
  have hf : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), ∀ W ∈ ball (d:ℂ) (window d),
      AnalyticAt ℂ (fun V => field A m a V x) W ∧ ‖field A m a W x‖ ≤ 2^29 := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with x hx
    intro W hw
    rw [mem_ball,dist_eq_norm] at hw
    exact broad_field ht hb hg ⟨ha,hx,hd⟩ hm hw.le
  refine ⟨average_holo (field_meas A m a) (by positivity : (0:ℝ) < 2^29) hf hv,?_⟩
  have he := hf.mono (fun x hh => (hh Z hv).2)
  refine (norm_integral_le_of_norm_le (integrable_const _) he).trans_eq ?_
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul]

end
end VortexM2.PanelTrace
