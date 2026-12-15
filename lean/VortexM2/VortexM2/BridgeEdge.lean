import VortexM2.BridgeProfile
import VortexM2.BridgeRatios

open Set MeasureTheory Filter
namespace VortexM2.Bridge
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ}

theorem small_weight (hm : 2 ≤ m) (hy : 0 ≤ y) : |weight m y - 1| ≤ y := by
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have he := mul_le_mul_of_nonneg_right ((div_le_one (by linarith : (0:ℝ)<m)).mpr hm') hy
  rw [abs_of_nonpos (sub_nonpos.mpr (weight_le m hy)),weight,neg_mul]
  linarith only [he,Real.add_one_le_exp (-(2/(m:ℝ)*y))]

theorem angular (hm : 2 ≤ m) (h : Tail.Point s y) (hs : s ∈ Ioc 0 Real.pi) :
    |s * Tail.edge m s y - mellinC (y/s)| ≤ 606*s := by
  have hn : 0 < kernelN s y := Limit.RaySource.npos ⟨hs,h.box.1,h.box.2⟩
  have hp := h.pos
  have ha := mul_le_mul (show |weight m y| ≤ 1 by
    rw [abs_of_pos (show 0 < weight m y from Real.exp_pos _)]
    exact weight_le m h.box.1) (flux_approx h) (abs_nonneg _) zero_le_one
  have hb := mul_le_mul ((small_weight hm h.box.1).trans h.box.2)
    (c_bound (y/s)) (abs_nonneg _) (show 0 ≤ 5*s by positivity)
  rw [← abs_mul,Pivot.flux_eq hp hn] at ha
  rw [← abs_mul] at hb
  rw [Tail.edge,Tail.mass,abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2,hp]

def slope (s : ℝ) := (1-s/Real.pi)/centerA s * centerZ s^2
def cancel (P : ℝ → ℝ) (s : ℝ) := s⁻¹ - mellinF0 P (centerZ s) * slope s

theorem jacobian (hs : s ∈ Ioc 0 Real.pi) :
    slope s = (s⁻¹-(2*Real.pi-s)⁻¹)*centerZ s^2 := by
  have hp := hs.1
  have ha := (half_pos hp).trans_le (Wall.qrange (Ioc_subset_Icc_self hs)).1
  have hu : 0 < 2*Real.pi-s := by linarith [hs.2,Real.pi_pos]
  unfold slope
  congr 1
  field_simp
  rw [centerA]
  field_simp
  ring

theorem cancel_eq (P : ℝ → ℝ) (hs : s ∈ Ioc 0 Real.pi) :
    s*cancel P s = mellinC (mellinQ P (centerZ s)) +
      s/(2*Real.pi-s)*(1-mellinC (mellinQ P (centerZ s))) := by
  rw [cancel,jacobian hs,mellin_c_f0_identity]
  have hp := hs.1
  have hu : 0 < 2*Real.pi-s := by linarith [hs.2,Real.pi_pos]
  field_simp
  ring

theorem edge_close (h : Frame P G Y) (hm : 2 ≤ m) (hs : s ∈ Ioc 0 Real.pi)
    (hu : s ≤ 1/10) : |Tail.edge m s (G s)-cancel P s| ≤ 610 := by
  have ha := angular hm ⟨hs.1,hu,(h.cap _ hs).1,(h.cap _ hs).2.2⟩ hs
  have hb := (c_change _ _).trans (mul_le_mul_of_nonneg_left (h.ratio hs) two_pos.le)
  have hh : 0 < 2*Real.pi-s := by linarith [Real.pi_gt_three]
  have hr : s/(2*Real.pi-s) ≤ s :=
    div_le_self hs.1.le (by linarith [Real.pi_gt_three])
  have he := abs_le.mp (c_bound (mellinQ P (centerZ s)))
  have hx := mul_le_mul_of_nonneg_left he.2 (div_nonneg hs.1.le hh.le)
  have hz := mul_le_mul_of_nonneg_left he.1 (div_nonneg hs.1.le hh.le)
  apply le_of_mul_le_mul_left _ hs.1
  rw [← abs_of_pos hs.1,← abs_mul,abs_of_pos hs.1,mul_sub,cancel_eq _ hs,abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2,hx,hz,hr,hs.1]

end
end VortexM2.Bridge
