import VortexM2.ContactArcComplete

open Set MeasureTheory Filter
namespace VortexM2.Layer
open Sector Band Vertical Source
noncomputable section
variable {m : ℕ} {d t y r s x z a b u v p q g c : ℝ} {G : ℝ → ℝ}

open Wall

/-- Restrict a lower Horner check to indices a through a+j-1. -/
def cells (p : Poly) (l : ℤ) (n a : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => Wall.test p l n (a+j) && cells p l n a j

theorem cells_ok {p : Poly} {l : ℤ} {n a j : ℕ} (hn : 0 < n) (hj : 0 < j)
    (h : cells (Wall.mul (-1) p) ((-l)*tick) n a j = true)
    (hz : z ∈ Icc ((a:ℝ)/n) (((a:ℝ)+j)/n)) : Wall.P p z ≤ (l:ℝ)/10000 := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [cells,Bool.and_eq_true] at h
    by_cases ha : ((a:ℝ)+j)/n ≤ z
    · have hh := Wall.test_ok h.1 hn (z := z)
        ⟨by simpa only [Nat.cast_add] using ha,
         by simpa only [Nat.cast_add,Nat.cast_succ,add_assoc] using hz.2⟩
      rw [Wall.mul_val] at hh
      unfold Wall.P unit
      norm_num [tick] at hh ⊢
      linarith only [hh]
    have hj' : 0 < j := Nat.pos_of_ne_zero (by intro he; simp [he,hz.1] at ha)
    exact ih hj' h.2 ⟨hz.1,(not_le.mp ha).le⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem walls_low (m : ℕ) :
    scan (Wall.mul (-1) (config m).low) (-10000*tick) 24 24 = true ∧
    cells (Wall.mul (-1) (config m).low) (-9000*tick) 6 3 3 = true ∧
    cells (Wall.mul (-1) (config m).low) (-8500*tick) 6 4 2 = true := by
  unfold config
  split
  · decide +kernel
  split
  · decide +kernel
  split <;> decide +kernel

theorem low_value (m : ℕ) (hz : z ∈ Icc 0 1) :
    Wall.P (config m).low z ≤ 1 ∧
    (1/2 ≤ z → Wall.P (config m).low z ≤ 9/10) ∧
    (2/3 ≤ z → Wall.P (config m).low z ≤ 17/20) := by
  obtain ⟨h1,h2,h3⟩ := walls_low m
  have h := Wall.upper (l := 10000) h1 (by decide) (by decide) (z := z)
    ⟨hz.1,by norm_num; linarith [hz.2]⟩
  refine ⟨by norm_num at h; exact h,?_,?_⟩
  · intro ha
    have he := cells_ok (l := 9000) (by decide) (by decide) h2 (z := z)
      ⟨by norm_num; linarith,by norm_num; linarith [hz.2]⟩
    norm_num at he
    linarith
  intro ha
  have he := cells_ok (l := 8500) (by decide) (by decide) h3 (z := z)
    ⟨by norm_num; linarith,by norm_num; linarith [hz.2]⟩
  norm_num at he
  linarith

end
end VortexM2.Layer
