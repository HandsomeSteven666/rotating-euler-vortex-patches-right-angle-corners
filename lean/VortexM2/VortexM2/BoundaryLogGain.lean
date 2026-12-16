import VortexM2.BoundaryLogPure

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

theorem gain_bounds (hm : 1 ≤ m) (hd : 0 < d) (ht : 0 ≤ t) :
    gain m d t ∈ Icc (0:ℝ) 1 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have he : |(mfoldPolarPoint m d t).im| ≤ d/m := by
    rw [mfoldPolarPoint,Complex.im_ofReal_mul,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (radius m ht)).trans ?_
    change |Real.sin (d/m)| ≤ d/m
    exact Real.abs_sin_le_abs.trans_eq (abs_of_pos (div_pos hd hp))
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,div_pow,le_div_iff₀ (by positivity)] at hh
  rw [gain]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by rwa [mul_comm])⟩

end
end VortexM2.BoundaryLog
