import VortexM2.GlobalQBill

open Set MeasureTheory Filter
namespace VortexM2.GlobalQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Fine (scale scale_pos)
variable {k n j : ℕ} {A L : Poly} {c : List ℕ}

def index (n : ℕ) := scale*scale / (2*(scale+bill n))

theorem index_le (n : ℕ) : 2*index n ≤ scale := by
  have hs : 0 < scale := by unfold scale; positivity
  have h : index n * (2*(scale+bill n)) ≤ scale * scale := Nat.div_mul_le_self _ _
  apply Nat.le_of_mul_le_mul_right _ hs
  rw [mul_comm 2, mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.le_add_right scale (bill n)))).trans h

theorem index_error (n : ℕ) :
    |(1 + (bill n:ℝ)/scale)⁻¹ - arg (index n)| ≤ 2/scale := by
  have hs := scale_pos
  have he := LogFit.div_error (scale*scale)
    (by have : 0 < scale := by unfold scale; positivity
        positivity : 0 < 2*(scale+bill n))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at he
  have ht : (1 + (bill n:ℝ)/scale)⁻¹ =
      2*(((scale:ℝ)*scale / (2*((scale:ℝ) + bill n))) / scale) := by
    have hp : 0 < (scale:ℝ) + bill n := by positivity
    rw [← one_div]
    field_simp
    ring
  rw [ht,arg,← mul_sub,← sub_div,abs_mul,abs_div,abs_of_pos hs,abs_of_pos
    (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hs.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem inv_dist (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |x⁻¹ - y⁻¹| ≤ |x-y| := by
  have hp := zero_lt_one.trans_le hx
  have hq := zero_lt_one.trans_le hy
  rw [← one_div, ← one_div, div_sub_div _ _ hp.ne' hq.ne', one_mul,mul_one,
    abs_div,abs_of_pos (mul_pos hp hq),abs_sub_comm]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hx hy)

theorem z_error (hs : s ∈ Ioc 0 Real.pi) (hn : Close s n) :
    |arg (index n) - centerZ s| ≤ 1/2^200 := by
  rw [abs_sub_comm,Bridge.z_eq hs,Bridge.ell, sub_eq_add_neg 1]
  have hh := inv_dist (le_add_of_nonneg_right (log_center hs).2)
    (show 1 ≤ 1 + (bill n:ℝ)/scale from le_add_of_nonneg_right (by positivity))
  rw [add_sub_add_left_eq_sub] at hh
  exact (abs_sub_le _ _ _).trans ((add_le_add (hh.trans (bill_error hs hn))
    (index_error n)).trans (by norm_num [tol,scale]))

end
end VortexM2.GlobalQ
