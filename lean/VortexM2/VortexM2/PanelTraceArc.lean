import VortexM2.PanelTraceChecks

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

def point (a x : ℝ) (Z : ℂ) := (Z-a)*x+a
def centerPoint (a x d : ℝ) := (d-a)*x+a

structure Arc (a x d : ℝ) : Prop where
  endpoint : a = 0 ∨ a = 2*Real.pi
  openUnit : x ∈ Ioo (0:ℝ) 1
  angle : d ∈ Ioc 0 Real.pi

theorem point_real (a x d : ℝ) : point a x d = (centerPoint a x d:ℂ) := by
  simp [point,centerPoint]

theorem point_move (a x d : ℝ) (Z : ℂ) (hx : 0 ≤ x) :
    ‖point a x Z-centerPoint a x d‖ = ‖Z-d‖*x := by
  rw [← point_real,show point a x Z - point a x d = (Z-d)*x by unfold point;ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]

theorem Arc.depth (h : Arc a x d) :
    d*x ≤ centerPoint a x d ∧ d*x ≤ 2*Real.pi-centerPoint a x d := by
  have hp := mul_le_of_le_one_right h.angle.1.le h.openUnit.2.le
  have ha := mul_le_of_le_one_right (show 0 ≤ 2*Real.pi-d by linarith only [h.angle.2,Real.pi_pos])
    h.openUnit.2.le
  unfold centerPoint
  rcases h.endpoint with he|he <;> rw [he] <;> constructor <;>
    linarith only [hp,ha,h.angle.2,mul_le_mul_of_nonneg_right h.angle.2 h.openUnit.1.le]

theorem Arc.interior (h : Arc a x d) : centerPoint a x d ∈ Ioo 0 (2*Real.pi) := by
  have hp := mul_pos h.angle.1 h.openUnit.1
  exact ⟨hp.trans_le h.depth.1,sub_pos.mp (hp.trans_le h.depth.2)⟩

theorem Arc.distance (h : Arc a x d) :
    d*(1-x) ≤ |centerPoint a x d-d| ∧ |centerPoint a x d-d| ≤ 2*Real.pi-d := by
  have he : centerPoint a x d-d = (a-d)*(1-x) := by unfold centerPoint;ring
  have hh : |a-d| ∈ Icc d (2*Real.pi-d) := by
    rcases h.endpoint with ha|ha
    · rw [ha,zero_sub,abs_neg,abs_of_pos h.angle.1]
      exact ⟨le_rfl,by linarith only [h.angle.2]⟩
    rw [ha,abs_of_nonneg (by linarith only [h.angle.2,Real.pi_pos] : 0 ≤ 2*Real.pi-d)]
    exact ⟨by linarith only [h.angle.2],le_rfl⟩
  rw [he,abs_mul,abs_of_pos (sub_pos.mpr h.openUnit.2)]
  exact ⟨mul_le_mul_of_nonneg_right hh.1 (sub_nonneg.mpr h.openUnit.2.le),
    (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ h.openUnit.1.le)).trans hh.2⟩

theorem Arc.gap_pos (h : Arc a x d) : 0 < |centerPoint a x d-d| :=
  lt_of_lt_of_le (mul_pos h.angle.1 (sub_pos.mpr h.openUnit.2)) h.distance.1

end
end VortexM2.PanelTrace
