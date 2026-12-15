import VortexM2.LogFitShift

open Set MeasureTheory Filter
namespace VortexM2.LogFit
noncomputable section
open Finset
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i : Fin 32} {k n a' b' : ℕ}
open Fine (scale scale_pos)
open Block
open Window (gap node)
variable {c : Block}
open Bridge (R)

open Bridge (shift)

def divisor (z : ℕ) (l : ℤ) := ((scale:ℤ)^2 - z*l).toNat

def shiftCode (z : ℕ) (l : ℤ) : ℕ := z * scale^2 / divisor z l + 1

theorem divisor_eq {z : ℕ} {l : ℤ} (hz : (z:ℝ)/scale ∈ Ioc (0:ℝ) (1/127))
    (hl : (l:ℝ)/scale ≤ 43) :
    (divisor z l:ℝ) = (1 - (z:ℝ)/scale*((l:ℝ)/scale)) * (scale:ℝ)^2 ∧
      0 < divisor z l := by
  have hp : 0 < 1 - (z:ℝ)/scale*((l:ℝ)/scale) := by linarith only [(safe hz hl).1]
  have he : ((((scale:ℤ)^2 - z*l):ℤ):ℝ) =
      (1 - (z:ℝ)/scale*((l:ℝ)/scale)) * (scale:ℝ)^2 := by
    push_cast
    have hs := scale_pos
    field_simp
    ring
  have hd : (0:ℤ) < (scale:ℤ)^2 - z*l := by
    have h := (mul_pos hp (pow_pos scale_pos 2)).trans_eq he.symm
    exact_mod_cast h
  unfold divisor
  exact ⟨by rw [← Int.cast_natCast, Int.toNat_of_nonneg hd.le, he], by omega⟩

theorem round_up (a : ℕ) (hb : 0 < b') :
    |(a:ℝ) / b' - ((a / b' + 1 : ℕ):ℝ)| ≤ 1 := by
  have hp : (0:ℝ) < b' := by exact_mod_cast hb
  have he : ((a / b' : ℕ):ℝ) ≤ (a:ℝ) / b' :=
    (le_div_iff₀ hp).mpr (by exact_mod_cast Nat.div_mul_le_self a b')
  rw [Nat.cast_add, Nat.cast_one, abs_le]
  constructor <;> linarith only [he,(abs_le.mp (div_error a hb)).2]

theorem shift_round {z : ℕ} {l : ℤ} (hz : (z:ℝ)/scale ∈ Ioc (0:ℝ) (1/127))
    (hl : (l:ℝ)/scale ≤ 43) :
    |shift ((z:ℝ)/scale) ((l:ℝ)/scale) - (shiftCode z l:ℝ)/scale| ≤ 1 / scale := by
  obtain ⟨he,hp⟩ := divisor_eq hz hl
  have hh := round_up (z * scale^2) hp
  have hid : shift ((z:ℝ)/scale) ((l:ℝ)/scale) =
      (((z * scale^2:ℕ):ℝ) / divisor z l) / scale := by
    rw [he,shift]
    push_cast
    have hs := scale_pos
    have hd : 0 < 1 - (z:ℝ)/scale*((l:ℝ)/scale) := by linarith only [(safe hz hl).1]
    generalize 1 - (z:ℝ)/scale*((l:ℝ)/scale) = d at hd ⊢
    field_simp
    ring
  rw [hid, ← sub_div, abs_div, abs_of_pos scale_pos]
  exact div_le_div_of_nonneg_right hh scale_pos.le

end
end VortexM2.LogFit
