import VortexM2.PrismTerms
import VortexM2.PrismFlux

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Sector
open Margin (w)
open Exchange (cut corner)
variable {M A : ℝ}

def envelope (m : ℕ) (F P : ℝ → ℝ) (M δ s t : ℝ) :=
  128*δ*M+101/25*Fold.major P t+2*δ*M*|kernel m F s t|

theorem Order.pointwise (h : Order m F) (hs : s ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 Real.pi)
    (hδ : δ ∈ Icc (1/32768:ℝ) (1/1024)) (hd : s ≤ δ) (ha : |P s| ≤ M) (hb : |P t| ≤ M) :
    |Exchange.kernel m F P (cut m) (corner m) s t| ≤ envelope m F P M δ s t := by
  have he : Exchange.kernel m F P (cut m) (corner m) s t =
      head m F P s t - side m F P s t +
      2*(P t*Sector.height m (F t))*w m F s*(s*kernelU s (F s)) -
      Exchange.changeWeight m F P s t*kernel m F s t := by
    unfold Exchange.kernel kernel head side
    ring
  rw [he,envelope]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans ?_) (h.deposit P hs (hd.trans hδ.2) ht))) ?_)
  · exact (add_le_add (h.head_le hs ht hd ha (h.weight ht))
      (h.side_le hs ht hδ.1 hd hb (h.weight hs))).trans_eq (by ring)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h.difference hs ht hd ha hb) (abs_nonneg _)

theorem Order.payment (h : Order m F) (hs : s ∈ Ioc 0 Real.pi) (hp : Fold.Size P A)
    (hM : 0 ≤ M) (hd : 0 ≤ δ) :
    Integrable (envelope m F P M δ s) phaseMeasure ∧
    (∫ t, envelope m F P M δ s t ∂phaseMeasure) ≤
      128*δ*M*Real.pi+101/25*A+2*δ*M*(Real.pi*meanNorm m/100) := by
  have hc : Integrable (fun _ => 128*δ*M) phaseMeasure :=
    (continuous_const.intervalIntegrable _ _).1
  have hb := hp.int.const_mul (101/25:ℝ)
  obtain ⟨hi,hu⟩ := h.integral hs
  have hj := hi.abs.const_mul (2*δ*M)
  refine ⟨(hc.add'' hb).add'' hj,?_⟩
  unfold envelope
  have ha : (∫ _ : ℝ, 128*δ*M ∂phaseMeasure) = 128*δ*M*Real.pi := by
    rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_const,
      smul_eq_mul,sub_zero,mul_comm]
  rw [integral_add (hc.add'' hb) hj,integral_add hc hb,ha,
    integral_const_mul,integral_const_mul]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp.bound (by norm_num)))
    (mul_le_mul_of_nonneg_left hu (by positivity))

end
end VortexM2.Prism
