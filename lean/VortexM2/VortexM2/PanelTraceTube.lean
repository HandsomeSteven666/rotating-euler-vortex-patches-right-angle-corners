import VortexM2.PanelTraceArc

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open Metric

def tube (d : ℝ) := d/(32*(aperture d)^2)
def disk (d : ℝ) := d/aperture d

theorem ap_pos (d : ℝ) : 0 < aperture d := by linarith only [(aperture_range d).1]
theorem tube_pos (hd : 0 < d) : 0 < tube d := by
  have := ap_pos d
  unfold tube
  positivity
theorem disk_pos (hd : 0 < d) : 0 < disk d := div_pos hd (ap_pos d)

theorem tube_scale (d : ℝ) : tube d = disk d/(32*aperture d) := by
  unfold tube disk
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

theorem disk_le (hd : 0 < d) : disk d ≤ d/16 :=
  div_le_div_of_nonneg_left hd.le (by norm_num) (aperture_range d).1

theorem tube_le (hd : 0 < d) : tube d ≤ disk d / 512 := by
  rw [tube_scale]
  exact div_le_div_of_nonneg_left (disk_pos hd).le (by norm_num)
    (by linarith only [(aperture_range d).1])

theorem tube_small (hd : 0 < d) : tube d < d/128 := by
  linarith only [tube_le hd,disk_le hd,hd]

theorem disk_move (hx : x ∈ Ioo (0:ℝ) 1) (hz : ‖Z-d‖ ≤ r) :
    ‖point a x Z-centerPoint a x d‖ ≤ r := by
  rw [point_move a x d Z hx.1.le]
  exact (mul_le_of_le_one_right (norm_nonneg _) hx.2.le).trans hz

theorem difference_move (hx : x ∈ Ioo (0:ℝ) 1) :
    ‖(point a x Z-Z)-((centerPoint a x d-d:ℝ):ℂ)‖ = ‖Z-d‖*(1-x) := by
  rw [show (point a x Z-Z)-((centerPoint a x d-d:ℝ):ℂ) =
    ((d:ℂ)-Z)*((1-x:ℝ):ℂ) by unfold point centerPoint; push_cast; ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hx.2),norm_sub_rev]

theorem difference_close (h : Arc a x d) (hz : ‖Z-d‖ < disk d/2) :
    ‖point a x Z-Z‖ ≤ 2*|centerPoint a x d-d| := by
  have he := norm_sub_le_norm_sub_add_norm_sub (point a x Z-Z) ((centerPoint a x d-d:ℝ):ℂ) 0
  rw [sub_zero,sub_zero,difference_move h.openUnit,Complex.norm_real,Real.norm_eq_abs] at he
  have hp : ‖Z-d‖ ≤ d := by linarith only [hz,disk_le h.angle.1,h.angle.1]
  linarith only [he,h.distance.1,mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h.openUnit.2.le)]

end
end VortexM2.PanelTrace
