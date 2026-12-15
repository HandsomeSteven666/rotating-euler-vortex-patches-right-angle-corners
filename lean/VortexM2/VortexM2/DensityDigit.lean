import VortexM2.DensityMass
import VortexM2.DensityEncode

open Set MeasureTheory Filter
namespace VortexM2.Density
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val mul add sum_val mul_val)
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ} {A H : Poly}

theorem half_pos : 0 < half := by unfold half;positivity

theorem radix_pos : 0 < radix := mul_pos two_pos half_pos

theorem drop {a : ℤ} (h : mass (a::A) < half) : mass A < half := by
  rw [mass] at h
  omega

theorem read {a : ℤ} (h : mass (a::A) < half) :
    last (pack (a::A)) = a ∧ high (pack (a::A)) = pack A := by
  have hb := mass_pos A
  rw [mass] at h
  have hr : a+half < radix := by rw [radix];omega
  have hl : 0 ≤ a+half := by omega
  have hu : last (pack (a::A)) = a := by
    rw [last,pack,add_right_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hl hr,
      add_sub_cancel_right]
  refine ⟨hu,?_⟩
  rw [high,hu,pack,add_sub_cancel_left,Int.mul_ediv_cancel_left _ radix_pos.ne']

theorem zero (h : mass A < half) (hz : pack A = 0) : mass A = 0 := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    obtain ⟨he,hf⟩ := read h
    rw [hz] at he hf
    have hl : last 0 = 0 := by
      rw [last,zero_add,Int.emod_eq_of_lt half_pos.le
        (by rw [radix];linarith only [half_pos] : half < radix),sub_self]
    have hv : high 0 = 0 := by simp [high,hl]
    rw [← he,hl,mass,ih (drop h) (hf.symm.trans hv)]
    simp

theorem extract_ok (n : ℕ) (h : mass A < half) : mass A ≤ extract n (pack A) := by
  induction n generalizing A with
  | zero =>
    rw [extract]
    split
    · rename_i he
      exact (zero h he).le
    · rw [radix]
      linarith only [h,half_pos]
  | succ n ih =>
    cases A with
    | nil =>
      have hh := ih (A:=[]) h
      have hl : last 0 = 0 := by
        rw [last,zero_add,Int.emod_eq_of_lt half_pos.le
          (by rw [radix];linarith only [half_pos] : half < radix),sub_self]
      simpa only [extract,pack,hl,show high 0 = 0 by simp [high,hl],
        Int.natAbs_zero,Nat.cast_zero,zero_add] using hh
    | cons a A =>
      obtain ⟨he,hf⟩ := read h
      rw [extract,he,hf,mass]
      exact add_le_add le_rfl (ih (drop h))

end
end VortexM2.Density
