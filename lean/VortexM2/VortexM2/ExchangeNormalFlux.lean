import VortexM2.ExchangeBias

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

def ratioSinh (x : ℝ) := if x = 0 then 1 else Real.sinh x / x
def ratioSin (x : ℝ) := if x = 0 then 1 else Real.sin x / x

theorem sinh_ratio (x : ℝ) : x*ratioSinh x = Real.sinh x := by
  unfold ratioSinh
  split
  · subst x;simp
  rename_i hx
  exact mul_div_cancel₀ _ hx

theorem sin_ratio (x : ℝ) : x*ratioSin x = Real.sin x := by
  unfold ratioSin
  split
  · subst x;simp
  rename_i hx
  exact mul_div_cancel₀ _ hx

def divisor (s y q : ℝ) := ((q*ratioSinh (y/2))^2+(ratioSin (s/2))^2)/2
def normalFlux (s y q : ℝ) := s+q*ratioSinh y / divisor s y q

theorem divisor_eq (hs : 0 < s) (he : s*z = y) :
    divisor s y z = kernelN s y / s^2 := by
  have hv : Real.sinh (y/2)/s = z*ratioSinh (y/2)/2 := by
    rw [← sinh_ratio (y/2),div_eq_iff hs.ne']
    rw [← he]
    ring
  have ht : Real.sin (s/2)/s = ratioSin (s/2)/2 := by
    rw [← sin_ratio (s/2),div_eq_iff hs.ne']
    ring
  rw [← Pivot.cell_eq hs,Pivot.cell,divisor,hv,ht]
  ring

theorem divisor_floor (hs : s ∈ Ioc 0 Real.pi) (he : s*z = y) :
    1/8 ≤ divisor s y z := by
  have hx : Clip.limit s ≤ kernelN s y :=
    kernelN_angular_minorant (by rw [abs_of_pos hs.1];exact hs.2)
  have hl : 1/8 ≤ 2/Real.pi^2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [Real.pi_lt_four,Real.pi_pos]
  rw [divisor_eq hs.1 he,le_div_iff₀ (sq_pos_of_pos hs.1)]
  exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans hx

theorem normal_flux (hs : 0 < s) (he : s*z = y) :
    normalFlux s y z = s*kernelU s y := by
  have hv : Real.sinh y = s*(z*ratioSinh y) := by rw [← mul_assoc,he,sinh_ratio]
  rw [normalFlux,divisor_eq hs he,div_div_eq_mul_div,kernelU,mul_add,mul_one,
    ← mul_div_assoc,hv]
  ring

end
end VortexM2.Exchange
