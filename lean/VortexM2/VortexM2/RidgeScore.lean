import VortexM2.RidgeTangent
import VortexM2.RidgeBenefit
import VortexM2.RidgeIdentity

open Set MeasureTheory
namespace VortexM2.Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)
local notation "U" => (unit:ℝ)
local notation "L" => (base:ℝ)
variable {D S : Box} {c k : ℝ}

def Enclosed (D : Box) (d t : ℝ) := Frame D (coord d) (val t)
def Weigh (m : ℕ) (S : Box) (y : ℝ) := P * Sector.weight m y ∈ Icc (S.lo:ℝ) S.hi

theorem raw_le (h : Enclosed D d t) (g : Enclosed S s y) (hb : 0 < bottom S)
    (hd : d ∈ Icc 0 Real.pi) (hs : Sector.Regular d s) :
    (gain D S:ℝ) - loss (majorRatio D S) ≤ U * kernelW d t s y := by
  obtain ⟨hn,hm,hw⟩ := lower hd hs t y
  have he := ratio h g hb
  rw [← target_id d t s y hn] at he
  have hl := account (div_pos (mul_pos (Real.exp_pos _) hm) hn) he
  have hp := benefit_le h g (by
    rw [H_id]
    exact mul_pos (mul_pos (mul_pos (mul_pos two_pos (val_pos _)) (val_pos _))
      (sq_pos_of_pos pp)) hm)
  rw [← boost_id d t s y hm] at hp
  change _ ≤ -2 * U * Real.log (target d t s y) at hl
  rw [gain,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  simp only [Nat.cast_ofNat] at hp hl ⊢
  have hu := mul_le_mul_of_nonneg_left hw up.le
  simp only [Nat.cast_ofNat] at hu
  linarith only [hp,hl,hu]

theorem signed_le (hw : Weigh m S y) (u v : ℕ) :
    (↑(Int.ofNat (S.lo*(u-v)) - Int.ofNat (S.hi*(v-u))):ℝ) ≤
       P * Sector.weight m y * ((u:ℝ)-v) := by
  rw [Int.cast_sub,Int.ofNat_eq_coe,Int.ofNat_eq_coe,Int.cast_natCast,Int.cast_natCast,Nat.cast_mul,Nat.cast_mul]
  rcases le_total v u with he|he
  · rw [Nat.cast_sub he,Nat.sub_eq_zero_of_le he,Nat.cast_zero,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_right hw.1 (sub_nonneg.mpr (Nat.cast_le.mpr he))
  rw [Nat.cast_sub he,Nat.sub_eq_zero_of_le he,Nat.cast_zero,mul_zero]
  linarith only [mul_le_mul_of_nonneg_right hw.2 (sub_nonneg.mpr (Nat.cast_le.mpr he))]

theorem score_le (h : Enclosed D d t) (g : Enclosed S s y) (hb : 0 < bottom S)
    (hw : Weigh m S y) (hd : d ∈ Icc 0 Real.pi) (hs : Sector.Regular d s) :
    (score D S:ℝ) / (P*U) ≤ Sector.weight m y * kernelW d t s y := by
  rw [div_le_iff₀ (mul_pos pp up)]
  refine le_trans (signed_le hw (gain D S) (loss (majorRatio D S))) ?_
  exact (mul_le_mul_of_nonneg_left (raw_le h g hb hd hs)
    (mul_nonneg pp.le (show 0 ≤ Sector.weight m y from (Real.exp_pos _).le))).trans_eq (by ring)

end
end VortexM2.Ridge
