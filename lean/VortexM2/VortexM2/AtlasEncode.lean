import VortexM2.AtlasData2
import VortexM2.AtlasData3
import VortexM2.NearQuadTrace

open Set MeasureTheory Filter
namespace VortexM2.Atlas
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val add mul mul_val sum_val)
open Density (mass pack mass_add mass_mul mass_pos pack_add pack_mul decode)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ} {i j k : ℕ}

open Density (radix)

def packed (i : ℕ) := offset i + radix*radius i

theorem pack_next (i : ℕ) (X Y : Poly) :
    pack (next i X Y) = 2*packed i*pack Y-2304*pack X := by
  rw [next,pack_add,pack_add,pack_mul,pack_mul,pack,pack_mul,packed]
  ring

theorem pack_series (i : ℕ) (A X Y : Poly) :
    pack (series i A X Y) = compute (packed i) A (pack X) (pack Y) := by
  induction A generalizing X Y with
  | nil => rfl
  | cons a A ih => rw [series,pack_add,pack_mul,ih,pack_next,compute]

theorem pack_vector (i : ℕ) (A : Poly) : pack (vector A i) = raw A i := by
  have he : pack (coeff A i) = compute (packed i) A 1 (packed i) := by
    rw [coeff,pack_series]
    simp [pack,packed]
  unfold vector raw
  simp only [pack_add,pack_mul,pack,he,packed]
  ring

theorem radius_pos (i : ℕ) : 0 < radius i := by unfold radius;split <;> norm_num
theorem radius_le (i : ℕ) : radius i ≤ 3 := by unfold radius;split <;> norm_num
theorem center_bound (hi : i ≤ 16) : 0 ≤ center i ∧ center i ≤ 96 := by
  unfold center
  omega
theorem offset_bound (hi : i ≤ 16) : |offset i| ≤ 48 := by
  rw [offset,abs_le]
  have he := center_bound hi
  omega
theorem base_pos (A : Poly) : 0 < base A := by unfold base Density.scale; positivity

end
end VortexM2.Atlas
