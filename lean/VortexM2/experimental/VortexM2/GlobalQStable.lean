import VortexM2.GlobalQRound

open Set MeasureTheory Filter
namespace VortexM2.GlobalQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Fine (scale scale_pos)
variable {k n j : ℕ} {A L : Poly} {c : List ℕ}

theorem stable (ha : Atlas.test A = true) (ht : test A = true)
    (hn : 2*n ≤ scale) (hz : z ∈ Icc (0:ℝ) 1) (he : |arg n - z| ≤ 1/96) :
    |mellinQ (Hol.source A) z - evaluate A n| ≤ 4 * |arg n - z| + 2/scale := by
  have hh : ‖((arg n:ℝ):ℂ) - (z:ℂ)‖ ≤ 1/96 := by
    rw [← Complex.ofReal_sub,Complex.norm_real, Real.norm_eq_abs]
    exact he
  have hl := (Atlas.control ha z hz _ hh).2
  rw [Disk.q_real,Disk.q_real,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_sub_comm (mellinQ _ _)] at hl
  exact (abs_sub_le _ _ _).trans (add_le_add hl (fixed ha ht hn))

theorem acc (ha : Atlas.test A = true) (ht : test A = true)
    (hn : 2*n ≤ scale) (hz : z ∈ Icc (0:ℝ) 1) (he : |arg n - z| ≤ 1/2^200) :
    |mellinQ (Hol.source A) z - evaluate A n| ≤ 1/2^197 := by
  exact (stable ha ht hn hz (he.trans (by norm_num))).trans
    ((add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) le_rfl).trans
      (by norm_num [scale]))

theorem pair (hn : 2*n ≤ scale) (hz : z ∈ Icc (0:ℝ) 1) (he : |arg n - z| ≤ 1/2^200) :
    |mellinQ Bridge.P2 z - evaluate Density.a2 n| ≤ 1/2^197 ∧
    |mellinQ Bridge.P3 z - evaluate Density.a3 n| ≤ 1/2^197 := by
  have h₂ := acc Atlas.test2 test2 hn hz he
  have h₃ := acc Atlas.test3 test3 hn hz he
  rw [Hol.source,Density.original2] at h₂
  rw [Hol.source,Density.original3] at h₃
  exact ⟨h₂,h₃⟩

end
end VortexM2.GlobalQ
