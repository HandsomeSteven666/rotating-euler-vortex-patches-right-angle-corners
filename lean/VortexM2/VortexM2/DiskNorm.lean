import VortexM2.DiskRead

open Set MeasureTheory Filter
namespace VortexM2.Disk
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {G P : ℝ → ℝ} {Y M : ℝ} {A H : Poly} {X Z V T : ℂ}

open Density

theorem audited (ht : audit A = true) :
    2*weight (coeff A) ≤ 3*base A ∧ 22*slope (coeff A) ≤ base A := by
  have he : pack (coeff A) = compute A 1 (radix-43) := by
    rw [coeff,pack_series]
    simp [pack,sub_eq_add_neg,add_comm]
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq,← he] at ht
  have hp := pair_eq 96 ((coeff_cost A).trans_lt ht.1.1.1) ht.1.1.2
  rw [hp] at ht
  exact ⟨ht.1.2,ht.2⟩

def value : Poly → ℂ → ℂ
  | [], _ => 0
  | a::p, z => (a:ℂ) + z*value p z

theorem value_real (A : Poly) (x : ℝ) : value A x = (Wall.val A x:ℂ) := by
  induction A with
  | nil => simp [value,Wall.val]
  | cons a A ih => simp [value,Wall.val,ih]

theorem value_holo (A : Poly) (X : ℂ) : AnalyticAt ℂ (value A) X := by
  induction A with
  | nil => exact analyticAt_const
  | cons a A ih => exact analyticAt_const.add (analyticAt_id.mul ih)

theorem value_le (A : Poly) (hx : ‖X‖ ≤ 2) : ‖value A X‖ ≤ (weight A:ℝ) := by
  induction A with
  | nil => simp [value,weight]
  | cons a A ih =>
    rw [value,weight,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
      Int.cast_natCast,Int.cast_natAbs,Int.cast_abs]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simp
    rw [norm_mul]
    exact mul_le_mul hx ih (norm_nonneg _) (by norm_num)

theorem value_diff (A : Poly) (hx : ‖X‖ ≤ 2) (hz : ‖Z‖ ≤ 2) :
    ‖value A X - value A Z‖ ≤ (slope A:ℝ)*‖X-Z‖ := by
  induction A with
  | nil => simp [value,slope]
  | cons a A ih =>
    rw [value,value,add_sub_add_left_eq_sub,slope,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
      show X * value A X - Z * value A Z =
        value A X * (X-Z) + Z * (value A X-value A Z) by ring,add_mul,mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (value_le _ hx) (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul hz ih (norm_nonneg _) (by norm_num)

end
end VortexM2.Disk
