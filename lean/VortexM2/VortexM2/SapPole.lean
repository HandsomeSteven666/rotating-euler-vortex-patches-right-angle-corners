import VortexM2.SapChain

open Set MeasureTheory Filter
namespace VortexM2.Sap
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog

theorem nearest (hm : 2 ≤ m) (hk : k < m) (hs : s ∈ Ioc 0 Real.pi) :
    Real.cos (Orbit.angle m k s) ≤ Real.cos (s/m) := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have ht := hs.1
  have h1 : s/m ≤ Orbit.angle m k s := by
    rw [Orbit.angle]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  have h2 : s/m ≤ 2*Real.pi-Orbit.angle m k s := by
    have hn : (k:ℝ)+1 ≤ m := by exact_mod_cast hk
    rw [Orbit.angle,le_sub_iff_add_le,← add_div,div_le_iff₀ (by positivity)]
    linarith only [hs.2,mul_le_mul_of_nonneg_left hn Real.pi_pos.le]
  rcases le_total (Orbit.angle m k s) Real.pi with he|he
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) he h1
  · rw [← Real.cos_two_pi_sub (Orbit.angle m k s)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith only [he]) h2

theorem distance (hm : 2 ≤ m) (hk : k < m) (hs : s ∈ Ioc 0 Real.pi) (hr : 0 ≤ r) :
    5/8*(s/m) ≤ ‖(r:ℂ)-polarUnit (Orbit.angle m k s)‖ := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have ht := hs.1
  have ha : s/m ≤ Real.pi/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hs.2,mul_le_mul_of_nonneg_left hp Real.pi_pos.le]
  have hh : (5:ℝ)/8 ≤ 2/Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith only [Real.pi_lt_d2]
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans
    ((Real.mul_le_sin (by positivity) ha).trans ?_)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,polarUnit]
  dsimp only
  linarith only [Real.sin_sq_add_cos_sq (Orbit.angle m k s),Real.sin_sq_add_cos_sq (s/m),
    sq_nonneg (r-Real.cos (s/m)),mul_le_mul_of_nonneg_left (nearest hm hk hs) hr]

theorem pole_bound (hm : 2 ≤ m) (hk : k < m) (hs : s ∈ Ioc 0 Real.pi) (hr : 0 ≤ r) :
    ‖pole (width m s) (polarUnit (Orbit.angle m k s)) r‖ ≤ 2/5 := by
  have hh := distance hm hk hs hr
  have hp := hs.1
  have he : 0 < m := by omega
  rw [pole,norm_div,norm_mul,polarUnit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (width_pos (by omega) hp),div_le_iff₀ (lt_of_lt_of_le (by positivity) hh),
    width,div_mul_eq_div_div_swap]
  linarith only [hh]

theorem modes_bound (hm : m ∈ Icc 2 3) (hs : s ∈ Ioc 0 Real.pi) (F : ℝ → ℝ) (j : ℕ) :
    |modes m F s s j| ≤ 3*(2/5)^j := by
  have hg (k : ℕ) (hk : k ∈ Finset.range m) :
      |(mode (width m s) (polarUnit (Orbit.angle m k s)) (Primitive.rad m (F s)) j).re| ≤
        (2/5)^j := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [mode,norm_mul,norm_pow,polarUnit_norm,one_pow,one_mul,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (pole_bound hm.1 (Finset.mem_range.mp hk) hs
      (Real.exp_pos _).le) _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hg).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm.2) (by positivity)

end
end VortexM2.Sap
