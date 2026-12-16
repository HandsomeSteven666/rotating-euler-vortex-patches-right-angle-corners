import VortexM2.ShelfControlPoint

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Exchange (cut corner)
open Margin (w)
variable {M A B H L : ℝ}

def billRow (P : ℝ → ℝ) (M A B H L s : ℝ) :=
  (2*(4+L)*Real.pi+H)*Fold.major P s + (8*B+M*H)*s + (8*Real.pi*B+12*A+1/320)

theorem constant_integral (x : ℝ) : (∫ _ : ℝ, x ∂phaseMeasure) = x*Real.pi := by
  rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm]

variable (h : Control m F P M A B H L)
include h

theorem Control.payment (hs : s ∈ Ioc 0 Real.pi) :
    Integrable (guard m F P M L s) phaseMeasure ∧
    (∫ t, guard m F P M L s t ∂phaseMeasure) + 1/320 ≤ billRow P M A B H L s := by
  have hc : Integrable (fun _ => 2*Fold.major P s*(4+L)) phaseMeasure :=
    (continuous_const.intervalIntegrable _ _).1
  have hb := h.size0.int.const_mul (8*s+8*Real.pi)
  have hh := h.size.int.const_mul (12:ℝ)
  have hj := (h.order.integral hs).1.abs.const_mul (Fold.major P s + s*M)
  refine ⟨((hc.add'' hb).add'' hh).add'' hj,?_⟩
  unfold guard billRow
  rw [integral_add ((hc.add'' hb).add'' hh) hj,integral_add (hc.add'' hb) hh,integral_add hc hb,
    constant_integral,integral_const_mul,integral_const_mul,integral_const_mul]
  have hM := h.positive.1
  have hp := hs.1
  have ha : 0 ≤ Fold.major P s := abs_nonneg _
  refine (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h.integral (by positivity)))
    (mul_le_mul_of_nonneg_left h.size.bound (by norm_num)))
    (mul_le_mul_of_nonneg_left (h.norm s hs) (by positivity))) le_rfl).trans_eq ?_
  ring

theorem Control.row (hf : Continuous F) (hc : ContinuousOn P (Icc 0 Real.pi))
    (hs : s ∈ Ioc 0 Real.pi)
    (he : |C s - Exchange.profile m F P s| ≤ 1/320) :
    |C s| ≤ billRow P M A B H L s := by
  obtain ⟨hi,hu⟩ := h.payment hs
  have hj : Integrable (Exchange.kernel m F P (cut m) (corner m) s) phaseMeasure :=
    (Exchange.kernel_cont m hf hc s).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hv := norm_integral_le_integral_norm (μ:=phaseMeasure)
    (Exchange.kernel m F P (cut m) (corner m) s)
  simp only [Real.norm_eq_abs] at hv
  have ht : |Exchange.profile m F P s| ≤ ∫ t, guard m F P M L s t ∂phaseMeasure :=
    hv.trans (integral_mono_ae hj.abs hi ((regular_ae s).mono fun _ hh => h.le hs hh.1))
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans he)).trans ?_
  rw [add_comm]
  exact (add_le_add ht le_rfl).trans hu

end
end VortexM2.Shelf
