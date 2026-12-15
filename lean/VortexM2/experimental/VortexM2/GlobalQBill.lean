import VortexM2.GlobalQLog

open Set MeasureTheory Filter
namespace VortexM2.GlobalQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Fine (scale scale_pos)
variable {k n j : ℕ} {A L : Poly} {c : List ℕ}

def bill (n : ℕ) := 2 * Polar.logNat pic - (Polar.logNat n + Polar.logNat (other n))

theorem log_center (hs : s ∈ Ioc 0 Real.pi) :
    -Real.log (centerArg s) = 2*Real.log Real.pi - (Real.log s + Real.log (2*Real.pi-s)) ∧
      0 ≤ -Real.log (centerArg s) := by
  have hp := Real.pi_pos
  have ht := hs.1
  have hu : 0 < 2*Real.pi-s := by linarith only [hp,hs.2]
  have he : centerArg s = s*(2*Real.pi-s)/Real.pi^2 := by
    rw [centerArg,centerA]
    field_simp
    ring
  rw [he]
  constructor
  · rw [Real.log_div (by positivity) (by positivity),Real.log_mul ht.ne' hu.ne',
      Real.log_pow,Nat.cast_ofNat]
    ring
  · apply neg_nonneg.mpr
    apply Real.log_nonpos (by positivity)
    rw [div_le_iff₀ (by positivity),one_mul]
    linarith only [sq_nonneg (Real.pi-s)]

theorem truncate (hx : 0 ≤ x) (he : |x-((k:ℝ)-j)/scale| ≤ y) :
    |x-((k-j:ℕ):ℝ)/scale| ≤ y := by
  rcases le_total j k with h|h
  · rwa [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,sub_zero,abs_of_nonneg hx]
    have hh : (k:ℝ)-j ≤ 0 := sub_nonpos.mpr (by exact_mod_cast h)
    exact le_trans ((le_sub_self_iff x).mpr (div_nonpos_of_nonpos_of_nonneg hh scale_pos.le))
      ((le_abs_self _).trans he)

theorem bill_error (hs : s ∈ Ioc 0 Real.pi) (hn : Close s n) :
    |-Real.log (centerArg s) - (bill n:ℝ)/scale| ≤ 36*tol := by
  have hp := read_error Real.pi_pos (Real.pi_lt_four.le.trans (by norm_num))
    (pic_bound.trans (by linarith only [tp,mul_lt_mul_of_pos_left Real.pi_gt_three tp]))
  have ha := read_error hs.1 (hs.2.trans (Real.pi_lt_four.le.trans (by norm_num)))
    (main_close hs.1 hn)
  have hu : 0 < 2*Real.pi-s := by linarith only [Real.pi_pos,hs.2]
  have hb := read_error hu (by linarith only [Real.pi_lt_four,hs.1]) (other_close hs hn)
  apply truncate (log_center hs).2
  rw [(log_center hs).1,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have he : 2*Real.log Real.pi - (Real.log s + Real.log (2*Real.pi-s)) -
      (2*(Polar.logNat pic:ℝ) - ((Polar.logNat n:ℝ)+Polar.logNat (other n)))/scale =
      2*(Real.log Real.pi - readLog pic) -
        ((Real.log s-readLog n) + (Real.log (2*Real.pi-s)-readLog (other n))) := by
    unfold readLog; ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num))
    ((abs_add_le _ _).trans (add_le_add ha hb))).trans_eq (by ring)

end
end VortexM2.GlobalQ
