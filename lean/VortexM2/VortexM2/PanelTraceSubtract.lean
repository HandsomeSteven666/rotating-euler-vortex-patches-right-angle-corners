import VortexM2.PanelTraceUniform

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

def origin (m : ℕ) (F : ℝ → ℝ) := ∫ s, row m F 0 0 s ∂phaseMeasure
def slope (m : ℕ) (F : ℝ → ℝ) := ∫ s, column m s (rad m (F s)) ∂phaseMeasure
def constantTerm (m : ℕ) (F : ℝ → ℝ) (t : ℝ) :=
  2*origin m F + (1-weight m t)*slope m F

theorem sweep_linear (hm : 1 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (x w : ℝ) :
    2*sweep m s 0 (rad m x) w =
      2*sweep m s 0 (rad m x) 1 + (1-w)*column m s (rad m x) := by
  rw [column_eq hm hs,sweep_split hm (Orbit.cosine_lt hs),Primitive.rad_sq]
  ring

theorem subtract_eq (hm : 2 ≤ m) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi) :
    residual m F d =
      (m:ℝ)/d^2 * ((∫ s, row m F (-d) (F d) s ∂phaseMeasure) +
        (∫ s, row m F d (F d) s ∂phaseMeasure) - constantTerm m F (F d)) := by
  have hs := (hf.cap d hd).1
  have h0 := (row_int hf m 0 (t:=0) le_rfl).const_mul 2
  have h1 := (full_area hm hf).1.const_mul (1-weight m (F d))
  have h2 := row_int hf m (-d) hs
  have h3 := row_int hf m d hs
  have he : density m F d =ᵐ[phaseMeasure] fun s =>
      (m:ℝ)/d^2 * ((row m F (-d) (F d) s + row m F d (F d) s) -
        (2*row m F 0 0 s + (1-weight m (F d))*column m s (rad m (F s)))) := by
    filter_upwards [regular_ae d] with s hx
    rw [density,BoundaryLog.trace,sweep_linear (by omega : 1 ≤ m) hx.1]
    simp only [row,add_zero,← sub_eq_add_neg]
    ring
  have hi := integral_sub (h2.add h3) (h0.add h1)
  simp only [Pi.add_apply] at hi
  rw [BoundaryLog.residual,integral_congr_ae he,integral_const_mul,hi,
    integral_add h2 h3,integral_add h0 h1,integral_const_mul,integral_const_mul,
    constantTerm,origin,slope]

end
end VortexM2.PanelTrace
