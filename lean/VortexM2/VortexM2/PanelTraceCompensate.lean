import VortexM2.PanelTraceSharp

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

variable {α : ℤ}

def corrected (m : ℕ) (F : ℝ → ℝ) (α : ℤ) (d : ℝ) :=
  fixed m F d - gain m d (F d)*(areaMean m F-target m α)

theorem correct_diff (hm : 2 ≤ m) (hf : Bridge.Frame P F y)
    (hd : d ∈ Ioc 0 Real.pi) (n : ℕ) (α : ℤ) :
    corrected m F α d - adjusted m n F α d =
      Primitive.total m F d - approximation m n F d := by
  rw [corrected,fixed_eq hm hf hd,adjusted,(split_area hm hf hd n).2]
  ring

theorem correct_cap (hm : 2 ≤ m) (hf : Bridge.Frame P F y)
    (hd : d ∈ Ioc 0 Real.pi) (ha : |areaMean m F-target m α| ≤ slack) :
    |Primitive.total m F d - corrected m F α d| ≤ slack := by
  rw [corrected,fixed_eq hm hf hd,sub_sub_cancel,abs_mul]
  have hg := gain_bounds (by omega : 1 ≤ m) hd.1 (hf.cap d hd).1
  rw [abs_of_nonneg hg.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hg.2).trans ha

theorem correct_error (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (α : ℤ) (i : Fin 7) (hx : x ∈ Icc (1:ℝ) 2) :
    let L := (2:ℝ)^i.val*x
    |corrected m F α (Limit.angle L) - discreteValue m 24 F α i x hx| ≤
      factor 24 * price m 24 * (L-1) + 2101/10^21 := by
  have hd := Limit.angle_phase (Limit.angle_ge i.val hx)
  have he := integral8 hm.1 hg hd (Atlas.graph_bound ht hg hd) 24
  have hl (v : ℝ) : Real.log (Real.pi/Limit.angle v) = v-1 := by
    rw [Limit.angle,Real.log_div Real.pi_pos.ne' (by positivity),
      Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [hl,← mul_assoc,← correct_diff hm.1 hg hd 24 α] at he
  exact (abs_sub_le _ _ _).trans (add_le_add he
    (discrete_error ht hg hm (by decide : 24 ≤ 29) α i hx))

end
end VortexM2.PanelTrace
