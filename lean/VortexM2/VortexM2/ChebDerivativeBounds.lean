import VortexM2.CandidateMonotonicity

namespace VortexM2

theorem abs_sin_nat_bound (n : ℕ) (θ : ℝ) :
    |Real.sin ((n:ℝ)*θ)| ≤ (n:ℝ)*|Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show ((n+1:ℕ):ℝ)*θ = (n:ℝ)*θ+θ by push_cast; ring,Real.sin_add]
    calc
      |Real.sin ((n:ℝ)*θ) * Real.cos θ + Real.cos ((n:ℝ)*θ) * Real.sin θ|
          ≤ |Real.sin ((n:ℝ)*θ) * Real.cos θ| + |Real.cos ((n:ℝ)*θ) * Real.sin θ| :=
        abs_add_le _ _
      _ ≤ |Real.sin ((n:ℝ)*θ)|+|Real.sin θ| := by
        rw [abs_mul,abs_mul]
        exact add_le_add
          (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩))
          (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩))
      _ ≤ ((n:ℝ)+1)*|Real.sin θ| := by linarith
      _ = ((n+1:ℕ):ℝ)*|Real.sin θ| := by push_cast; rfl

theorem chebEval_differentiable (n : ℕ) : Differentiable ℝ (chebEval n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact differentiable_const (1:ℝ)
  | one => exact differentiable_id
  | more n h0 h1 => exact (((differentiable_const (2:ℝ)).mul differentiable_id).mul h1).sub h0

theorem chebEval_deriv_abs_le (n : ℕ) {z : ℝ} (hz : |z|<1) :
    |deriv (chebEval n) z| ≤ (n:ℝ)^2 := by
  let θ := Real.arccos z
  have hz' := abs_lt.mp hz
  have hc : Real.cos θ = z := Real.cos_arccos hz'.1.le hz'.2.le
  have hp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
    (Real.arccos_pos.mpr hz'.2)
    (lt_of_le_of_ne (Real.arccos_le_pi _) (fun h => (not_le_of_gt hz'.1) (Real.arccos_eq_pi.mp h)))
  have hd := ((chebEval_differentiable n).differentiableAt (x:=Real.cos θ)).hasDerivAt.comp θ
    (Real.hasDerivAt_cos θ)
  have hc' := ((Real.hasDerivAt_cos ((n:ℝ)*θ)).comp θ ((hasDerivAt_id θ).const_mul (n:ℝ)))
  have he : (chebEval n ∘ Real.cos) = (fun t => Real.cos ((n:ℝ)*t)) :=
    funext (chebEval_cos n)
  rw [he] at hd
  have H := hd.unique hc'
  simp only [hc,neg_mul,zero_sub,one_mul,mul_one] at H
  have hm : deriv (chebEval n) z * Real.sin θ = (n:ℝ)*Real.sin ((n:ℝ)*θ) := by linarith
  have ha := congrArg abs hm
  rw [abs_mul (deriv (chebEval n) z) (Real.sin θ),abs_mul (n:ℝ) (Real.sin ((n:ℝ)*θ)),
    abs_of_nonneg hp.le,abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg n)] at ha
  have hi := mul_le_mul_of_nonneg_left (abs_sin_nat_bound n θ) (Nat.cast_nonneg n)
  apply (le_of_mul_le_mul_right _ hp)
  rw [ha]
  simpa only [abs_of_nonneg hp.le,pow_two, mul_assoc] using hi

#print axioms chebEval_deriv_abs_le
end VortexM2
