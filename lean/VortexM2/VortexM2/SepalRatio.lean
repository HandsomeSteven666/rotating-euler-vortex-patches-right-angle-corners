import VortexM2.SepalRange

open Filter Set
namespace VortexM2.Sepal
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def ratio (s : ℝ) := 2*(Real.pi-s)/(2*Real.pi-s)

theorem range_ratio (hs : s ∈ Ioc 0 Real.pi) : ratio s ∈ Icc (0:ℝ) 1 := by
  have hp : 0 < 2*Real.pi-s := by linarith only [Real.pi_pos,hs.2]
  rw [ratio]
  exact ⟨div_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr hs.2)) hp.le,
    (div_le_one hp).mpr (by linarith only [hs.1])⟩

theorem cross (hs : s ∈ Ioc 0 Real.pi)
    (ha : |a-Real.pi| ≤ 1/2^120) (hb : |b-s| ≤ 1/2^101) :
    1 ≤ 2*a-b ∧ |(2*a-b)*ratio s-2*(a-b)| ≤ 1/2^98 := by
  have h := range_ratio hs
  have he : (2*Real.pi-s)*ratio s = 2*(Real.pi-s) := by
    rw [ratio,mul_div_cancel₀ _ (by linarith only [Real.pi_pos,hs.2])]
  have hc : |2*a-b-(2*Real.pi-s)| ≤ 1/2^100 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
      (abs_le.mp hb).1,(abs_le.mp hb).2]
  refine ⟨by linarith only [hs.2,Real.pi_gt_three,(abs_le.mp hc).1],?_⟩
  have hv : |(2*a-b-(2*Real.pi-s))*ratio s| ≤ 1/2^100 := by
    rw [abs_mul,abs_of_nonneg h.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) h.2).trans hc
  rw [abs_le]
  constructor <;> linarith only [he,(abs_le.mp hv).1,(abs_le.mp hv).2,
    (abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

theorem drift (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |deriv i t + ratio (Grove.angle t)*(value i t)^2| ≤ 1/2^95 := by
  have hh := cross (Mask.near (time_domain hi ht)).domain
    (show |factor-Real.pi| ≤ 1/2^120 from Stem.link_pi) (Stem.frequency_bound hi ht)
  have hp := range hi ht
  let a := 2*factor-frequency i t
  have hu : 1 ≤ a := hh.1
  refine (le_mul_of_one_le_left (abs_nonneg _) hu).trans ?_
  rw [← abs_of_nonneg (zero_le_one.trans hu),← abs_mul]
  have hw : |(a*ratio (Grove.angle t)-2*(factor-frequency i t))*value i t^2| ≤
      1/2^98*(2:ℝ)^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (value i t))]
    exact mul_le_mul hh.2 (pow_le_pow_left₀ hp.1 hp.2 2) (sq_nonneg _) (by norm_num)
  rw [show a*(deriv i t+ratio (Grove.angle t)*value i t^2) =
    ((2*factor-frequency i t)*deriv i t+2*(factor-frequency i t)*value i t^2) +
      (a*ratio (Grove.angle t)-2*(factor-frequency i t))*value i t^2 by unfold a;ring]
  exact (abs_add_le _ _).trans ((add_le_add (residual hi ht) hw).trans (by norm_num))

def realZ (t : ℝ) := centerZ (Grove.angle t)

theorem evolve (hs : t ∈ Icc (0:ℝ) 128) :
    HasDerivAt realZ (-(ratio (Grove.angle t)*realZ t^2)) t := by
  have hd := (Mask.near hs).domain
  have hp := Real.pi_pos
  have hh := hd.1
  have hv : 0 < 2*Real.pi-Grove.angle t := by linarith only [hp,hd.2]
  have ha : 0 < 1-Grove.angle t/(2*Real.pi) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith only [hp,hd.2]))
  have he := (centerZ_deriv hh hd.2).comp t (Stem.angle_deriv t)
  convert he using 1
  rw [realZ,ratio,centerA]
  field_simp
  ring

end
end VortexM2.Sepal
