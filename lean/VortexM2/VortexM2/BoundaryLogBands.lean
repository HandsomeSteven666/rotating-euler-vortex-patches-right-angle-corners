import VortexM2.BoundaryLogFinite

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {α : ℤ} {η : ℝ}

theorem long_zero (m n : ℕ) (F : ℝ → ℝ) {L : ℝ} (hL : L ≤ 5) :
    long m n F (Limit.angle L) = 0 := by
  have h : Real.exp (L-1) ≤ 96 := by
    refine (Real.exp_le_exp.mpr (by linarith only [hL] : L-1 ≤ 4)).trans ?_
    rw [show (4:ℝ)=(4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Atlas.exp_one 4).trans (by norm_num)
  apply long_end
  rw [Limit.angle,show 1-L = -(L-1) by ring,Real.exp_neg,← mul_assoc,← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _),mul_comm (96:ℝ)]
  exact mul_le_mul_of_nonneg_left h Real.pi_pos.le

def assembled (m n : ℕ) (F : ℝ → ℝ) (α : ℤ) (L : ℝ) :=
  let d := Limit.angle L
  short m F d + (if L ≤ 5 then 0 else long m n F d) + gain m d (F d)*target m α

theorem assembled_eq (hm : 2 ≤ m) (hf : Bridge.Frame P F y) (n : ℕ) (α : ℤ)
    {L : ℝ} (hL : 1 ≤ L) :
    adjusted m n F α (Limit.angle L) = assembled m n F α L := by
  rw [separated hm hf (Limit.angle_phase hL),assembled]
  by_cases h : L ≤ 5
  · rw [if_pos h,long_zero m n F h]
  rw [if_neg h]

def ModeBands (m n : ℕ) (F : ℝ → ℝ) (α : ℤ) (η : ℝ) : Prop :=
  ∀ i : Fin 7, ∀ u ∈ Icc (1:ℝ) 2,
    let L := (2:ℝ)^i.val*u
    let d := Limit.angle L
    |assembled m n F α L| + gain m d (F d)*slack ≤ η*(4*Real.pi*L)

theorem modes_iff (hm : 2 ≤ m) (hf : Bridge.Frame P F y) :
    ModeBands m n F α η ↔ SharedBands m n F α η := by
  unfold ModeBands SharedBands
  refine forall_congr' fun i => forall_congr' fun u => forall_congr' fun hu => ?_
  dsimp only
  rw [assembled_eq hm hf n α (Limit.angle_ge i.val hu)]

end
end VortexM2.BoundaryLog
