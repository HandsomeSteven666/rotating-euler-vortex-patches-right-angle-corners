import VortexM2.BoughPolynomial

open Set MeasureTheory Filter
namespace VortexM2.Bough
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Wall (Poly val mul add sum_val mul_val)
open Density (mass scale decode radix half pack pack_add pack_mul mass_add mass_mul mass_pos)
open Density (a2 a3 high last half_pos radix_pos)
def weight : Poly → ℤ
  | [] => 0
  | a::p => (a.natAbs:ℤ) + weight p

def slope : Poly → ℤ
  | [] => 0
  | _::p => weight p + slope p

def pair : ℕ → ℤ → ℤ × ℤ
  | 0, v => if v = 0 then (0,0) else (radix, radix)
  | n+1, v =>
    let b := pair n (high v)
    ((last v).natAbs + b.1, b.1 + b.2)

def audit (A : Poly) :=
  let b := pair 96 (compute A 1 (radix-7))
  decide (price A 1 8 < half) && decide (b.1 < half) &&
    decide (8*b.1 ≤ 15*base A) && decide (4*b.2 ≤ 3*base A)

set_option maxRecDepth 8192 in
theorem audit2 : audit a2 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem audit3 : audit a3 = true := by decide +kernel

theorem pair_pos (n : ℕ) (v : ℤ) : 0 ≤ (pair n v).1 := by
  induction n generalizing v with
  | zero =>
    unfold pair
    split
    · exact le_rfl
    · exact radix_pos.le
  | succ n ih =>
    rw [pair]
    exact add_nonneg (by positivity) (ih _)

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

theorem audited (ht : audit A = true) :
    8*weight (coeff A) ≤ 15*base A ∧ 4*slope (coeff A) ≤ 3*base A := by
  have he : pack (coeff A) = compute A 1 (radix-7) := by
    rw [coeff,pack_series]
    simp [pack,sub_eq_add_neg,add_comm]
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq,← he] at ht
  have hp := pair_eq 96 ((coeff_cost A).trans_lt ht.1.1.1) ht.1.1.2
  rw [hp] at ht
  exact ⟨ht.1.2,ht.2⟩

end
end VortexM2.Bough
