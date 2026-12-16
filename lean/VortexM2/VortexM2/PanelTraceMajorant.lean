import VortexM2.PanelTraceParameter

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

variable {α : ℤ}

def holomorphic (A : Wall.Poly) (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (Z : ℂ) :=
  liftValue A m F α (phase Z) / (((4*Real.pi:ℝ):ℂ)*Z)

theorem scale_lower (hl : 1 ≤ L) (hz : ‖Z-L‖ < spanL L) :
    1 ≤ ‖((4*Real.pi:ℝ):ℂ)*Z‖ := by
  have he := (abs_le.mp (abs_norm_sub_norm_le Z (L:ℂ))).1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hl)] at he
  have ht : 1/2 ≤ ‖Z‖ := by linarith only [he,hz,span_small L,hl]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 4*Real.pi)]
  exact le_trans (by linarith only [Real.pi_gt_three] : 1 ≤ 4*Real.pi*(1/2))
    (mul_le_mul_of_nonneg_left ht (by positivity))

theorem holomorphic_real (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hl : 1 ≤ L) (α : ℤ) :
    (holomorphic A m F α L).re = normalized m F α L := by
  rw [holomorphic,phase_real,← Complex.ofReal_mul,Complex.div_ofReal_re,
    lift_real ht hg hm (Limit.angle_phase hl),normalized]

theorem majorant (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hl : L ∈ Icc (1:ℝ) 128) (hz : ‖Z-L‖ < spanL L)
    (ha : |areaMean m F-target m α| ≤ slack) :
    AnalyticAt ℂ (holomorphic A m F α) Z ∧ ‖holomorphic A m F α Z‖ ≤ 2^438 := by
  have hh := scale_lower hl.1 hz
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le hh)
  have hd := Limit.angle_phase hl.1
  have hc := phase_near hl.1 hz
  have hp : AnalyticAt ℂ phase Z :=
    analyticAt_const.mul (analyticAt_const.sub analyticAt_id).cexp
  refine ⟨((lift_holo ht hg hm hd hc α).comp hp).div (analyticAt_const.mul analyticAt_id) hn,?_⟩
  rw [holomorphic,norm_div]
  exact (div_le_self (norm_nonneg _) hh).trans
    (lift_bound ht hg hm hd (angle_floor hl.2) hc.le ha)

end
end VortexM2.PanelTrace
