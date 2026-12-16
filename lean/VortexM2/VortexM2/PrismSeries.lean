import VortexM2.PrismCode

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open Polar

def correction (a b : ℕ) :=
  2*unit*a*(15*b^4+5*a^2*b^2+3*a^4)/(15*b^5)

theorem correction_exact {i j : ℕ} (hj : 0 < j) (hx : x = (i:ℝ)/j) :
    |2*x*LogFit.oddSum (x^2) 3 0 - (correction i j:ℝ)/unit| ≤ 1/(unit:ℝ) := by
  have h := LogFit.div_error (2*unit*i*(15*j^4+5*i^2*j^2+3*i^4))
    (show 0 < 15*j^5 by positivity)
  have he : 2*x*LogFit.oddSum (x^2) 3 0 =
      ((↑(2*unit*i*(15*j^4+5*i^2*j^2+3*i^4):ℕ):ℝ) / (↑(15*j^5:ℕ):ℝ))/unit := by
    rw [hx]
    norm_num [LogFit.oddSum,Finset.sum_range_succ,unit]
    field_simp
    ring
  rw [he,← sub_div,abs_div,abs_of_pos unit_pos]
  exact div_le_div_of_nonneg_right h unit_pos.le

theorem correction_error {i j : ℕ} (hj : 0 < j) (hx : x = (i:ℝ)/j)
    (h : x ∈ Icc (0:ℝ) (1/512)) :
    |Real.log ((1+x)/(1-x)) - (correction i j:ℝ)/unit| ≤ 1025/(unit:ℝ) := by
  have hs : x ∈ Icc (0:ℝ) (1/3) := ⟨h.1,h.2.trans (by norm_num)⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add
    ((LogFit.log_tail hs 3).trans (pow_le_pow_left₀ h.1 h.2 _))
    (correction_exact hj hx)).trans (by norm_num [unit]))

def mantissa (i j : ℕ) := anchor (index i j) + correction (rem i j) (logDen i j)

theorem mantissa_error {i j : ℕ} (hj : 0 < j) (hij : i ≤ j) :
    |Real.log (1+(i:ℝ)/j) - (mantissa i j:ℝ)/unit| ≤ 1027/(unit:ℝ) := by
  have hd : 512*j ≤ logDen i j := by unfold logDen;omega
  have hp : 0 < logDen i j := by omega
  have hh : (rem i j:ℝ) / logDen i j ∈ Icc (0:ℝ) (1/512) := by
    refine ⟨by positivity,?_⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left 512 (rem_bound i hj).le).trans hd
  have h := correction_error hp rfl hh
  have he : (1+(i:ℝ)/j - (1+fraction (index i j))) /
      (1+(i:ℝ)/j + (1+fraction (index i j))) = (rem i j:ℝ)/logDen i j := by
    rw [rem_real,logDen,fraction]
    push_cast
    field_simp
    ring
  rw [← he,← log_ratio (by positivity) (by unfold fraction;positivity)] at h
  rw [mantissa,Nat.cast_add,add_div,show Real.log (1+(i:ℝ)/j) - ((anchor (index i j):ℝ)/unit +
       (correction (rem i j) (logDen i j):ℝ)/unit) =
       (Real.log (1+fraction (index i j))-(anchor (index i j):ℝ)/unit) +
       (Real.log (1+(i:ℝ)/j)-Real.log (1+fraction (index i j))-
          (correction (rem i j) (logDen i j):ℝ)/unit) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (anchor_error (index_le hj hij)) h).trans
    (by norm_num [unit]))

end
end VortexM2.Prism
