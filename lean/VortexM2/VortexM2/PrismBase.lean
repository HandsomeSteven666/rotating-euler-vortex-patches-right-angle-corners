import VortexM2.PrismTables

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Exchange (corner)

theorem lo_radius : (1:ℝ)/8 ≤ 2/Real.pi^2 := by
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith only [Real.pi_lt_four,Real.pi_pos]

theorem top_n (hs : s ∈ Ioc 0 Real.pi) (y : ℝ) : 0 < kernelN s y := by
  have he : Clip.limit s ≤ kernelN s y :=
    kernelN_angular_minorant (by rw [abs_of_pos hs.1];exact hs.2)
  have hp := hs.1
  exact lt_of_lt_of_le (by unfold Clip.limit;positivity) he

theorem raw_hi (s : ℝ) (hy : y ∈ Icc (0:ℝ) (16/5)) :
    kernelN s y ≤ 2*Real.exp y := by
  have he := Real.exp_le_exp.mpr (show -y ≤ y by linarith only [hy.1])
  rw [kernelN, Real.cosh_eq]
  linarith only [he,Real.one_le_exp_iff.mpr hy.1,Real.neg_one_le_cos s]

theorem log_hi (hx : 0 < x) (hy : y ∈ Icc (0:ℝ) (16/5)) (h : x ≤ 2*Real.exp y) :
    Real.log x ≤ 4 := by
  have he := Real.log_le_log hx h
  rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne',Real.log_exp] at he
  linarith only [Real.log_two_lt_d9,he,hy.2]

theorem log_lo (hx : (1:ℝ)/2^n ≤ x) :
    -(n:ℝ)*Real.log 2 ≤ Real.log x := by
  have hl := Real.log_le_log (by positivity) hx
  rwa [Real.log_div one_ne_zero (by positivity),Real.log_pow,Real.log_one,zero_sub,
    ← neg_mul] at hl

theorem front_log (m : ℕ) (s : ℝ) (hy : y ∈ Icc (0:ℝ) (16/5)) :
    |Real.log (max (kernelN s y) (Clip.limit (corner m)))| ≤ 32 := by
  have hl : (1:ℝ)/2^45 ≤ Clip.limit (corner m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right lo_radius (sq_nonneg _))
    unfold corner
    split <;> norm_num
  have hu : Clip.limit (corner m) ≤ 2*Real.exp y := by
    have hc := Exchange.corner_mem m
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hy.1) two_pos.le)
    unfold Clip.limit
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.1.le hc.2 2) two_pos.le
  have he := hl.trans (le_max_right (kernelN s y) _)
  rw [abs_le]
  refine ⟨?_,(log_hi (lt_of_lt_of_le (by positivity) he) hy
    (max_le (raw_hi _ hy) hu)).trans (by norm_num)⟩
  have hh := log_lo he
  push_cast at hh
  linarith only [hh,Real.log_two_lt_d9]

theorem weighted_log (hs : s ∈ Ioc 0 Real.pi) (hy : y ∈ Icc (0:ℝ) (16/5))
    (hd : 1/32768 ≤ δ) (hl : s ≤ δ) :
    |s*Real.log (kernelN s y)| ≤ 24*δ := by
  have hp := hs.1
  have hq : 0 < δ := hp.trans_le hl
  have hu := log_hi (top_n hs y) hy (raw_hi s hy)
  rw [abs_le]
  refine ⟨?_,by linarith only [hl,hp,mul_le_mul_of_nonneg_left hu hp.le]⟩
  have ht : (1:ℝ)/2^33 ≤ Clip.limit δ := by
    refine le_trans ?_ (mul_le_mul lo_radius (pow_le_pow_left₀ (by norm_num) hd 2)
      (by positivity) (by positivity))
    norm_num
  have hv : Clip.limit δ ≤ kernelN s y*(δ/s)^2 := by
    have he : Clip.limit s ≤ kernelN s y :=
      kernelN_angular_minorant (by rw [abs_of_pos hp];exact hs.2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (sq_nonneg (δ/s)))
    unfold Clip.limit
    exact le_of_eq (by field_simp; ring)
  have he := log_lo (ht.trans hv)
  rw [Real.log_mul (top_n hs y).ne' (by positivity),Real.log_pow] at he
  push_cast at he
  have hr := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [le_sub_iff_add_le,le_div_iff₀ hp] at hr
  linarith only [mul_le_mul_of_nonneg_left he hp.le,hr,hl,hp,
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hp.le]

end
end VortexM2.Prism
