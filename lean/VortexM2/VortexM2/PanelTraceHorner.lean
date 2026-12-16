import VortexM2.PanelTraceEnvelope

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open Density (pack mass half radix last high)
open Atlas (base vector)
open Wall (Poly)

variable {i : ℕ}

open Disk (value)

theorem Envelope.step {p : ℕ × ℕ × ℕ} (h : Envelope A Z X p)
    (hz : ‖Z‖ ≤ reach i) (hx : ‖X‖ ≤ reach i) (a : ℤ) :
    Envelope (a::A) Z X (a.natAbs + roundUp i p.1, p.1 + roundUp i p.2.1,
      2*p.2.1 + roundUp i p.2.2) := by
  have hr := (norm_nonneg _).trans hz
  constructor
  · rw [value,Nat.cast_add]
    refine (norm_add_le _ _).trans (add_le_add (by simp [← Int.cast_natCast (R:=ℝ) a.natAbs, Int.natCast_natAbs]) ?_)
    rw [norm_mul]
    exact (mul_le_mul hz h.size (norm_nonneg _) hr).trans (round_dominates _ _)
  · rw [value,value,add_sub_add_left_eq_sub,Nat.cast_add,add_mul,
      show Z*value A Z-X*value A X = value A Z*(Z-X)+X*(value A Z-value A X) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right h.size (norm_nonneg _)
    rw [norm_mul]
    refine (mul_le_mul hx h.distance (norm_nonneg _) hr).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (round_dominates _ _) (norm_nonneg _)
  · rw [value_step,Nat.cast_add]
    refine (norm_add_le _ _).trans (add_le_add h.size ?_)
    rw [norm_mul]
    exact (mul_le_mul hz h.slope (norm_nonneg _) hr).trans (round_dominates _ _)
  · rw [value_step,value_step,add_sub_add_comm,
      show Z*deriv (value A) Z-X*deriv (value A) X =
        deriv (value A) Z*(Z-X)+X*(deriv (value A) Z-deriv (value A) X) by ring]
    have h1 : ‖deriv (value A) Z*(Z-X)‖ ≤ (p.2.1:ℝ)*‖Z-X‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right h.slope (norm_nonneg _)
    have h2 : ‖X*(deriv (value A) Z-deriv (value A) X)‖ ≤ (roundUp i p.2.2:ℝ)*‖Z-X‖ := by
      rw [norm_mul]
      refine (mul_le_mul hx h.variation (norm_nonneg _) hr).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (round_dominates _ _) (norm_nonneg _)
    refine (norm_add_le _ _).trans ((add_le_add h.distance
      ((norm_add_le _ _).trans (add_le_add h1 h2))).trans_eq ?_)
    push_cast
    ring

end
end VortexM2.PanelTrace
