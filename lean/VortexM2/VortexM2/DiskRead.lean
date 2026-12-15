import VortexM2.DiskEngine
import VortexM2.DensityModel

open Set MeasureTheory Filter
namespace VortexM2.Disk
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {G P : ℝ → ℝ} {Y M : ℝ} {A H : Poly} {X Z V T : ℂ}

open Density

theorem pair_pos (n : ℕ) (v : ℤ) : 0 ≤ (pair n v).1 := by
  induction n generalizing v with
  | zero =>
    unfold pair
    split
    · exact le_rfl
    · exact radix_pos.le
  | succ n ih =>
    rw [pair]
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (ih _))

theorem pair_zero (n : ℕ) : pair n 0 = (0,0) := by
  have hl : last 0 = 0 := by
    rw [last,zero_add,Int.emod_eq_of_lt half_pos.le
      (by rw [radix];linarith only [half_pos] : half < radix),sub_self]
  have hh : high 0 = 0 := by simp [high,hl]
  induction n with
  | zero => simp [pair]
  | succ n ih => simp [pair,hh,hl,ih]

theorem weights_zero (h : mass A = 0) : (weight A,slope A) = (0,0) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have hr := mass_pos A
    rw [mass] at h
    obtain ⟨ha,hb⟩ := Prod.mk.inj (ih (by omega))
    rw [weight,slope,ha,hb,show a = 0 by omega]
    norm_num

theorem pair_eq (n : ℕ) (hm : mass A < half) (hp : (pair n (pack A)).1 < half) :
    pair n (pack A) = (weight A,slope A) := by
  induction n generalizing A with
  | zero =>
    rw [pair] at hp ⊢
    split at hp
    · rename_i h
      rw [if_pos h]
      exact (weights_zero (Density.zero hm h)).symm
    · change radix < half at hp
      rw [radix] at hp
      linarith only [half_pos,hp]
  | succ n ih =>
    cases A with
    | nil => exact pair_zero _
    | cons a A =>
      obtain ⟨ha,hb⟩ := Density.read hm
      simp only [pair,hb,ha] at hp ⊢
      have hf := pair_pos n (pack A)
      rw [ih (Density.drop hm) (by omega),weight,slope]

end
end VortexM2.Disk
