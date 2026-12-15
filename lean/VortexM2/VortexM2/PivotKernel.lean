import VortexM2.PivotWave
import VortexM2.PivotHeight

open Set MeasureTheory Filter
namespace VortexM2.Pivot
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

/-- The quotient of the corrected kernel by (d/s)^2. -/
def scaled (m : ℕ) (d t s y : ℝ) :=
  lin d t s y^2 * rem (d/s*lin d t s y) - quad d t s y + 2*s*gap m d t*fluxPart s y

theorem balance (hm : m = 2 ∨ m = 3) (hd : 0 < d) (hs : 0 < s)
    (hn : 0 < kernelN s y) (t : ℝ) :
    d/s * wave d t s y = (d/s)^2 * scaled m d t s y + 2*height m t*kernelU s y := by
  have he := gap_eq hm hd t
  rw [wave,scaled]
  have hl : lin d t s y = 2*re d t*fluxPart s y - d/s*quad d t s y := rfl
  generalize lin d t s y = l at hl ⊢
  rw [flux_eq hs hn] at hl ⊢
  rw [← sub_eq_iff_eq_add.mpr he]
  rw [hl]
  field_simp
  ring

theorem scaled_eq (hm : m = 2 ∨ m = 3) (hd : d ∈ Ioc 0 Real.pi)
    (hs : Regular d s) (t y : ℝ) :
    K m d t s y = (d/s)^2 * scaled m d t s y := by
  rw [K,wave_eq hd hs,balance hm hd.1 hs.1.1 (side hd hs t y).1,add_sub_cancel_right]

theorem reduced_eq (hm : m = 2 ∨ m = 3) (hd : d ∈ Ioc 0 Real.pi)
    (hs : Regular d s) (t y : ℝ) :
    s * (weight m y * K m d t s y) = d^2 * (weight m y * scaled m d t s y / s) := by
  rw [scaled_eq hm hd hs]
  have hp := hs.1.1
  field_simp
  ring

end
end VortexM2.Pivot
