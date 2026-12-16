import VortexM2.OrbitReduce
import VortexM2.AngularShift

open Set MeasureTheory Filter
namespace VortexM2.Orbit
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m k n j : ℕ}

theorem arc_range (hm : 1 ≤ m) (hu : m ≤ 3) (hk : k < m) (hs : s ∈ Ioc 0 Real.pi) :
    s/3 ≤ min (angle m k s) (2*Real.pi - angle m k s) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hb : (m:ℝ) ≤ 3 := by exact_mod_cast hu
  have hj : (k:ℝ)+1 ≤ m := by exact_mod_cast hk
  have h1 : s/m ≤ angle m k s := by
    apply div_le_div_of_nonneg_right _ hp.le
    exact le_add_of_nonneg_left (by positivity)
  have h2 : s/m ≤ 2*Real.pi - angle m k s := by
    rw [le_sub_iff_add_le,angle,← add_div,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hj Real.pi_pos.le,hs.2]
  exact (div_le_div_of_nonneg_left hs.1.le hp hb).trans (le_min h1 h2)

theorem separated (hs : 0 < s) (hz : s/3 ≤ min x (2*Real.pi-x)) :
    s^2 / 162 ≤ 1 - Real.cos x := by
  have hx := (div_pos hs (by norm_num : (0:ℝ) < 3)).trans_le hz
  have hh := heightAmp_angular_floor (hx.trans_le (min_le_left _ _))
    (sub_pos.mp (hx.trans_le (min_le_right _ _))) 0
  have hl : s/18 ≤ heightAmp x 0 := by linarith only [hh,hz]
  have he := kernelN_as_amplitude x 0
  rw [kernelN,Real.cosh_zero] at he
  linarith only [he,pow_le_pow_left₀ (by positivity) hl 2]

theorem gap_floor (ha : s^2 / 162 ≤ 1-a) (hs : s ∈ Ioc 0 Real.pi) (hr : 0 ≤ r) :
    s^2 / 162 ≤ gap a r := by
  rw [gap]
  rcases le_total (1/2) r with h|h
  · have hp := (div_nonneg (sq_nonneg s) (by norm_num)).trans ha
    exact ha.trans ((le_mul_of_one_le_left hp (by linarith only [h])).trans
      (le_add_of_nonneg_left (sq_nonneg _)))
  have hu := pow_le_pow_left₀ hs.1.le (hs.2.trans Real.pi_lt_four.le) 2
  have hl : (1:ℝ)/2 ≤ 1-r := by linarith only [h]
  have hv : 0 ≤ 1-a := (div_nonneg (sq_nonneg _) (by norm_num)).trans ha
  exact le_trans (by linarith only [hu,pow_le_pow_left₀ (by norm_num) hl 2] :
    s^2 / 162 ≤ (1-r)^2) (le_add_of_nonneg_right (by positivity))

end
end VortexM2.Orbit
