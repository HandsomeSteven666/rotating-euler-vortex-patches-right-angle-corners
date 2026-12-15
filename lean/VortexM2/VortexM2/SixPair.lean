import VortexM2.SixBlend

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def Q (k x : ℝ) := k^2*x^2+(1-k^2)*(1-x^2)

theorem unit_sq (hx : x ∈ Icc (-1) 1) : x^2 ≤ 1 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]

theorem cos_unit (s : ℝ) : Real.cos s ∈ Icc (-1) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem neg_unit (s : ℝ) : -Real.cos s ∈ Icc (-1) 1 :=
  ⟨neg_le_neg (Real.cos_le_one _),neg_le.mp (by simpa using Real.neg_one_le_cos s)⟩

theorem q_mem (hk : k ∈ Icc (-1) 1) (hx : x ∈ Icc (-1) 1) : Q k x ∈ Icc 0 1 := by
  have h := sub_nonneg.mpr (unit_sq hx)
  refine ⟨add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr (unit_sq hk)) h),?_⟩
  unfold Q
  linarith only [mul_le_of_le_one_left (sq_nonneg x) (unit_sq hk),
    mul_le_of_le_one_left h (sub_le_self (1:ℝ) (sq_nonneg k))]

def pair (d s y : ℝ) := (Real.log (kernelN (s-d) (level-y)) +
  Real.log (kernelN (s+d) (level-y)))/2

theorem paired (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (y : ℝ) :
    pair d s y ≤ Real.log (Real.cosh (y-level)) + Real.cos d*(-Real.cos s)*wave y
      - 3/10*Q (Real.cos d) (-Real.cos s)*bend y := by
  obtain ⟨_,hl,hr⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
  have hc := Real.one_le_cosh (y-level)
  have ha := scaled_log (hl.trans_le hc) ((neg_le_neg hc).trans (Real.neg_one_le_cos _))
  have hb := scaled_log (hr.trans_le hc) ((neg_le_neg hc).trans (Real.neg_one_le_cos _))
  rw [pair,kernelN,kernelN,← Real.cosh_neg (level-y),neg_sub,bend,wave,Q]
  rw [Real.cos_sub] at ha ⊢
  rw [Real.cos_add] at hb ⊢
  have he := congrArg (fun z => z * (sec (y-level))^2)
    (show (Real.sin s * Real.sin d)^2 = (1-(Real.cos s)^2)*(1-(Real.cos d)^2) by
      rw [mul_pow,Real.sin_sq,Real.sin_sq])
  dsimp only at he
  linarith only [ha,hb,he]

theorem first_order (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (y : ℝ) :
    pair d s y ≤ Real.log (Real.cosh (y-level)) + Real.cos d*(-Real.cos s)*wave y :=
  (paired hd hs y).trans (sub_le_self _ (mul_nonneg
    (mul_nonneg (by norm_num) (q_mem (cos_unit d) (neg_unit s)).1) (sq_nonneg _)))

end
end VortexM2.Six
