import VortexM2.RationalCosTaylor

namespace VortexM2

theorem rational_exp_taylor_general {q : ℚ} (n : ℕ)
    (hq : |(q:ℝ)|/(n.succ:ℝ)≤1/2) :
    |Real.exp (q:ℝ)-(expTaylorRat q n:ℝ)| ≤ 2*|(q:ℝ)|^n/(n.factorial:ℝ) := by
  let z := ((q:ℝ):ℂ)
  have hz : ‖z‖=|(q:ℝ)| := by simp [z,Complex.norm_real,Real.norm_eq_abs]
  have H := Complex.exp_bound' (x:=z) (n:=n) (by rw [hz]; exact hq)
  have hEq : Complex.exp z-∑ i∈Finset.range n,z^i/(i.factorial:ℂ) =
      ((Real.exp (q:ℝ)-(expTaylorRat q n:ℝ):ℝ):ℂ) := by
    unfold z expTaylorRat
    push_cast
    rfl
  rw [hEq,Complex.norm_real,Real.norm_eq_abs,hz] at H
  exact H.trans_eq (by ring)

def coshTaylorRat (q : ℚ) (n : ℕ) : ℚ := (expTaylorRat q n+expTaylorRat (-q) n)/2

theorem rational_cosh_taylor_error {q : ℚ} (n : ℕ)
    (hq : |(q:ℝ)|/(n.succ:ℝ)≤1/2) :
    |Real.cosh (q:ℝ)-(coshTaylorRat q n:ℝ)| ≤ 2*|(q:ℝ)|^n/(n.factorial:ℝ) := by
  have H1 := rational_exp_taylor_general n hq
  have H2 := rational_exp_taylor_general (q:= -q) n (by simpa only [Rat.cast_neg,abs_neg] using hq)
  simp only [Rat.cast_neg,abs_neg] at H2
  unfold coshTaylorRat
  rw [Real.cosh_eq]
  push_cast
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
  rw [show Real.exp (q:ℝ)+Real.exp (-(q:ℝ))-
      ((expTaylorRat q n:ℝ)+(expTaylorRat (-q) n:ℝ)) =
      (Real.exp (q:ℝ)-(expTaylorRat q n:ℝ))+
      (Real.exp (-(q:ℝ))-(expTaylorRat (-q) n:ℝ)) by ring]
  exact (abs_add_le _ _).trans (by linarith only [H1,H2])

#print axioms rational_cosh_taylor_error
end VortexM2
