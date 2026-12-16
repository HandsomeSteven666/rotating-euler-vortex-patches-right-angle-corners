import VortexM2.PanelTraceDiameters
import VortexM2.PanelTraceScan
import VortexM2.PanelTraceTangent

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

open Atlas (coord)

theorem q_variation (ht : Atlas.test A = true) (hb : bends A = true)
    (hx : x ∈ Icc (0:ℝ) 1) (hz : ‖Z-x‖ ≤ 1/192) :
    ‖deriv (Disk.q A) Z‖ ≤ 3 ∧
      ‖deriv (Disk.q A) Z-deriv (Disk.q A) x‖ ≤ 56*‖Z-x‖ := by
  obtain ⟨i,hi,he⟩ := coord_cover hx
  obtain ⟨p,hp,hs,hv⟩ := scan_vector ht hb hi (he Z hz) (he x (by norm_num))
  have hr : 0 < (Atlas.radius i:ℝ) := by exact_mod_cast Atlas.radius_pos i
  have ha := Atlas.base_r A
  have hh : ‖(Atlas.radius i:ℂ)*(base A:ℂ)‖ = (Atlas.radius i:ℝ)*(base A:ℝ) := by
    rw [norm_mul,← Complex.ofReal_intCast,← Complex.ofReal_intCast (base A),
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hr,abs_of_pos ha]
  constructor
  · have hu := hp.slope.trans hs
    rw [coord_step,norm_mul,hh] at hu
    exact le_of_mul_le_mul_left (hu.trans_eq (by ring)) (mul_pos hr ha)
  have hu := hp.variation
  rw [coord_step,coord_step,← mul_sub,norm_mul,hh,coord,coord,← sub_div,
    sub_sub_sub_cancel_right,← mul_sub,norm_div,norm_mul,Complex.norm_ofNat,
    ← Complex.ofReal_intCast (Atlas.radius i),Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hu
  refine le_of_mul_le_mul_left (hu.trans ?_) (mul_pos hr ha)
  have h1 := mul_le_mul_of_nonneg_right hv (norm_nonneg (Z-x))
  rw [← mul_div_assoc,div_le_iff₀ hr]
  linarith only [h1]

end
end VortexM2.PanelTrace
