import VortexM2.GlobalQReal

open Set MeasureTheory Filter
namespace VortexM2.GlobalQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Fine (scale scale_pos)
variable {k n j : ℕ} {A L : Poly} {c : List ℕ}

def code (A : Poly) (n : ℕ) := raw A n * (scale:ℤ) / den A

def evaluate (A : Poly) (n : ℕ) := (code A n:ℝ) / scale

theorem floor_cost {i m : ℤ} (hp : (0:ℝ) < m) :
    |(i:ℝ)/m - ((i/m:ℤ):ℝ)| ≤ 1 := by
  have hm : (0:ℤ) < m := by exact_mod_cast hp
  have h₁ := Int.emod_nonneg i hm.ne'
  have h₂ := Int.emod_lt_of_pos i hm
  have he : (i:ℝ) = ((i%m:ℤ):ℝ) + (m:ℝ)*((i/m:ℤ):ℝ) := by
    exact_mod_cast (Int.emod_add_ediv i m).symm
  have ht : (0:ℝ) ≤ ((i%m:ℤ):ℝ) := by exact_mod_cast h₁
  have hu : ((i%m:ℤ):ℝ) < m := by exact_mod_cast h₂
  rw [he, add_div, mul_div_cancel_left₀ _ hp.ne',add_sub_cancel_right,
    abs_of_nonneg (div_nonneg ht hp.le),div_le_iff₀ hp,one_mul]
  exact hu.le

theorem fixed (ha : Atlas.test A = true) (ht : test A = true)
    (hn : 2*n ≤ scale) :
    |mellinQ (Hol.source A) (arg n) - evaluate A n| ≤ 2/scale := by
  have hp := den_pos ht
  have hs := scale_pos
  have hh := (div_le_div_of_nonneg_right (raw_error ha ht hn) hp.le).trans
    (show (4:ℝ) / den A ≤ 1/scale by
      rw [div_le_div_iff₀ hp hs, one_mul]
      exact den_lower ht)
  rw [← abs_of_pos hp, ← abs_div, sub_div, abs_of_pos hp,
    mul_div_cancel_left₀ _ hp.ne'] at hh
  have he := floor_cost (i:=raw A n * scale) hp
  rw [Int.cast_mul,Int.cast_natCast, mul_comm] at he
  have hu := div_le_div_of_nonneg_right he hs.le
  rw [← abs_of_pos hs, ← abs_div, sub_div, abs_of_pos hs] at hu
  have heq : ((scale:ℝ)*(raw A n:ℝ)/den A)/scale = (raw A n:ℝ)/den A := by field_simp; ring
  rw [heq] at hu
  exact (abs_sub_le _ _ _).trans ((add_le_add hh hu).trans_eq (by ring))

end
end VortexM2.GlobalQ
