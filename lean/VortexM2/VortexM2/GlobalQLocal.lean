import VortexM2.GlobalQStable
import VortexM2.PolarPlane

open Set MeasureTheory Filter
namespace VortexM2.GlobalQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Fine (scale scale_pos)
variable {k n j : ℕ} {A L : Poly} {c : List ℕ}

def tol : ℝ := 1/2^210
def Close (s : ℝ) (n : ℕ) := |(n:ℝ)/scale-s| ≤ tol*s
def pic : ℕ := 4*Polar.angBase 256
def other (n : ℕ) := 2*pic-n

theorem tp : 0 < tol := by unfold tol; positivity
theorem ts : tol ≤ 1/100 := by norm_num [tol]

theorem pic_bound : |(pic:ℝ)/scale-Real.pi| ≤ tol := by
  rw [pic]
  push_cast
  rw [show 4*(Polar.angBase 256:ℝ)/scale-Real.pi =
    2*(2*(Polar.angBase 256:ℝ)/scale - Real.pi/2) by ring, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ht := Polar.pi_error
  rw [abs_sub_comm] at ht
  push_cast at ht
  exact (mul_le_mul_of_nonneg_left ht (by norm_num)).trans (by norm_num [tol])

theorem positive (hs : 0 < s) (hn : |(n:ℝ)/scale-s| ≤ 4*tol*s) :
    0 < (n:ℝ)/scale := by
  have hh := mul_le_mul_of_nonneg_right ts hs.le
  linarith only [(abs_le.mp hn).1,hs,hh]

theorem relative (hx : 0 < x) (ht : 0 ≤ t) (hu : t ≤ 1/2)
    (he : |y-x| ≤ t*x) : |Real.log y - Real.log x| ≤ 2*t := by
  have hy : 0 < y := by
    linarith only [(abs_le.mp he).1,hx,mul_le_mul_of_nonneg_right hu hx.le]
  have hlo : x ≤ 2*y := by
    linarith only [(abs_le.mp he).1,mul_le_mul_of_nonneg_right hu hx.le]
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hy.ne' hx.ne',div_sub_one hx.ne'] at h₁
  rw [Real.log_div hx.ne' hy.ne',div_sub_one hy.ne'] at h₂
  have hh : Real.log x - Real.log y ≤ 2*t := h₂.trans ((div_le_iff₀ hy).mpr
    (by linarith only [(abs_le.mp he).1,mul_le_mul_of_nonneg_left hlo ht]))
  have hl := h₁.trans ((div_le_iff₀ hx).mpr (abs_le.mp he).2)
  exact abs_le.mpr ⟨by linarith only [hh], by linarith only [hl,ht]⟩

end
end VortexM2.GlobalQ
