import VortexM2.OffsetGeometry

open Set MeasureTheory Filter
namespace VortexM2.Offset
noncomputable section
open Sector Exchange
variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ} {F P C : ℝ → ℝ}

def path (s x r y q : ℝ) := kernelN (s+r*q) (x-y*q)
def speed (s x r y q : ℝ) :=
  (Real.sinh (x-y*q)*(-y) - (-Real.sin (s+r*q))*r) / path s x r y q

theorem path_pos (hs : s ∈ Ioc 0 Real.pi) (hr : |r| ≤ t) (ht : t ≤ s/2)
    (x y : ℝ) (hq : z ∈ Icc (0:ℝ) 1) :
    0 < path s x r y z ∧ s^2 ≤ 20*path s x r y z := by
  have hv : |r*z| ≤ s/2 := by
    rw [abs_mul,abs_of_nonneg hq.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hq.2).trans (hr.trans ht)
  have he := floor hs hv (x-y*z)
  exact ⟨by rw [path];linarith only [he,sq_pos_of_pos hs.1],he⟩

theorem path_deriv (h : 0 < path s x r y z) :
    HasDerivAt (fun q => Real.log (path s x r y q)) (speed s x r y z) z := by
  have hx := ((hasDerivAt_id' z).const_mul y).const_sub x
  have hs := ((hasDerivAt_id' z).const_mul r).const_add s
  simpa only [path,speed,kernelN,mul_one] using (hx.cosh.sub hs.cos).log h.ne'

theorem shift (hs : s ∈ Ioc 0 Real.pi) (hr : |r| ≤ t) (ht : t ≤ s/2)
    (hy : |y| ≤ 2*t) (x : ℝ) :
    |Real.log (kernelN (s+r) (x-y))-Real.log (kernelN s x)| ≤ 16*t/s := by
  have hp := fun z hz => path_pos hs hr ht x y (z:=z) hz
  have hd (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :=
    (path_deriv (hp z hz).1).hasDerivWithinAt (s:=Icc (0:ℝ) 1)
  have hv (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : ‖speed s x r y z‖ ≤ 16*t/s := by
    rw [Real.norm_eq_abs]
    exact direction hs.1 ((abs_nonneg _).trans hr) (hp z hz).1
      (gradient hs (hp z hz).2) hy hr
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hv
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa only [Real.norm_eq_abs,path,mul_zero,mul_one,sub_zero,add_zero,abs_one] using he

theorem log_raise (hx : 0 < x) (hz : 0 < z) :
    Real.log (max x z) = max (Real.log x) (Real.log z) := by
  rcases le_total x z with h|h
  · rw [max_eq_right h,max_eq_right (Real.log_le_log hx h)]
  rw [max_eq_left h,max_eq_left (Real.log_le_log hz h)]

theorem raised (hs : s ∈ Ioc 0 Real.pi) (hr : |r| ≤ t) (ht : t ≤ s/2)
    (hy : |y| ≤ 2*t) (x : ℝ) (hz : 0 < z) :
    |Real.log (max (kernelN (s+r) (x-y)) z)-Real.log (max (kernelN s x) z)| ≤ 16*t/s := by
  have hp := (path_pos hs hr ht x y (right_mem_Icc.mpr zero_le_one)).1
  simp only [path,mul_one] at hp
  rw [log_raise hp hz,log_raise (Prism.top_n hs x) hz]
  exact (abs_max_sub_max_le_abs _ _ _).trans (shift hs hr ht hy x)

end
end VortexM2.Offset
