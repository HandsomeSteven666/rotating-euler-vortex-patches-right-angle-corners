import VortexM2.GlobalQIndex

open Set MeasureTheory Filter
namespace VortexM2.GlobalQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Fine (scale scale_pos)
variable {k n j : ℕ} {A L : Poly} {c : List ℕ}

def factor (n : ℕ) : ℝ := (other n:ℝ) / (2*pic)

theorem pi_low : 2 ≤ (pic:ℝ)/scale := by
  linarith only [Real.pi_gt_three,ts,(abs_le.mp pic_bound).1]

theorem pi_pos : (0:ℝ) < pic := by
  have hh := (le_div_iff₀ scale_pos).mp pi_low
  exact lt_of_lt_of_le (mul_pos two_pos scale_pos) hh

theorem below (hs : s ∈ Ioc 0 Real.pi) (hn : Close s n) :
    n ≤ 2*pic := by
  have hh : (n:ℝ)/scale ≤ 2*((pic:ℝ)/scale) := by
    have hu := mul_le_mul_of_nonneg_left (hs.2.trans Real.pi_lt_four.le) tp.le
    linarith only [hu,hs.2,(abs_le.mp hn).2,Real.pi_gt_three,ts,(abs_le.mp pic_bound).1]
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right scale_pos] at hh
  exact_mod_cast hh

theorem factor_mem (n : ℕ) : factor n ∈ Icc (0:ℝ) 1 := by
  have hp := pi_pos
  refine ⟨by unfold factor; positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast (Nat.sub_le (2*pic) n)

theorem factor_error (hs : s ∈ Ioc 0 Real.pi) (hn : Close s n) :
    |Bridge.fac s - factor n| ≤ 2*tol := by
  have hp := pi_pos
  have hπ := Real.pi_pos
  have hx := scale_pos
  have he : Bridge.fac s - factor n =
      ((n:ℝ)/scale-s + s/Real.pi*(Real.pi-(pic:ℝ)/scale))/(2*((pic:ℝ)/scale)) := by
    rw [Bridge.fac,factor,other,Nat.cast_sub (below hs hn),Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < 2*((pic:ℝ)/scale)),div_le_iff₀ (by positivity)]
  have hu : |s/Real.pi| ≤ 1 := by
    rw [abs_of_pos (div_pos hs.1 hπ),div_le_iff₀ hπ,one_mul]
    exact hs.2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_sub_comm Real.pi]
  refine (add_le_add hn (mul_le_mul hu pic_bound (abs_nonneg _) zero_le_one)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (hs.2.trans Real.pi_lt_four.le) tp.le,
    mul_le_mul_of_nonneg_left pi_low tp.le,tp]

end
end VortexM2.GlobalQ
