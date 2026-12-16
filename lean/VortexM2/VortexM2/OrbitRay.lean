import VortexM2.OrbitRim

open Set MeasureTheory Filter
namespace VortexM2.Orbit
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m k n j : ℕ}

structure Ray (s a b r x y t : ℝ) : Prop where
  site : s ∈ Icc Tail.cut Real.pi
  unit : a^2+b^2 = 1
  sep : s^2/162 ≤ 1-a
  rad : r ∈ Icc (0:ℝ) 1
  arg : t ∈ Icc (0:ℝ) 1
  cos : |x| ≤ 1
  sin : |y| ≤ 1
  dcos : |a-x| ≤ noise s
  dsin : |b-y| ≤ noise s
  drad : |r-t| ≤ noise s

theorem atan_lip (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a-b| := by
  have he := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C:=1) (fun z _ => (Real.hasDerivAt_arctan z).hasDerivWithinAt) (fun z _ => by
      rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
      exact div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg z)))
      (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs,one_mul] using he

theorem atan_bound (a : ℝ) : |Real.arctan a| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith only [Real.arctan_lt_pi_div_two a,
    Real.neg_pi_div_two_lt_arctan a,Real.pi_lt_four]

namespace Ray
variable (h : Ray s a b r x y t)
include h

theorem ca : |a| ≤ 1 := by nlinarith only [h.unit,sq_nonneg b,sq_abs a,abs_nonneg a]
theorem sb : |b| ≤ 1 := by nlinarith only [h.unit,sq_nonneg a,sq_abs b,abs_nonneg b]

theorem sep_turn : s^2/162 ≤ (1-a)*(1+r) :=
  h.sep.trans (le_mul_of_one_le_right ((div_nonneg (sq_nonneg _) (by norm_num)).trans h.sep)
    (le_add_of_nonneg_right h.rad.1))

theorem small_turn : s*|(1-r)*b/((1-a)*(1+r))| ≤ 26 := by
  have hs := (range h.site).1
  have hp : 0 < 1-a := (by positivity : 0 < s^2/162).trans_le h.sep
  have hu : b^2 ≤ 2*(1-a) := by linarith only [h.unit,sq_nonneg (1-a)]
  have he : s*|b| ≤ 18*(1-a) := by
    have hh : (s*|b|)^2 ≤ (18*(1-a))^2 := by
      rw [mul_pow,sq_abs]
      refine (mul_le_mul (show s^2 ≤ 162*(1-a) by linarith only [h.sep]) hu
        (sq_nonneg _) (by positivity)).trans_eq (by ring)
    exact le_of_sq_le_sq hh (by positivity)
  have hl := h.rad.1
  rw [abs_div,abs_of_pos (by positivity : 0 < (1-a)*(1+r)),
      abs_mul,abs_of_nonneg (sub_nonneg.mpr h.rad.2),← mul_div_assoc,
      div_le_iff₀ (by positivity)]
  linarith only [he,hp,mul_nonneg hp.le hl,mul_nonneg (mul_nonneg hs.le hl) (abs_nonneg b)]

end Ray

end
end VortexM2.Orbit
