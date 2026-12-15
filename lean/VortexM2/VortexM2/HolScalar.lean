import VortexM2.HolConstants

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

def scalar (A H : Poly) (a b : ℝ) (Z : ℂ) :=
  (a:ℂ) + (2*Disk.poly A Z - Z*(Disk.poly A Z)^2) +
    (1-(Disk.q A Z)^2)*((b:ℂ) + endpoint H (Disk.shift Z (Real.log R)))

theorem scalar_real (A H : Poly) (a b z : ℝ) :
    scalar A H a b z = (Density.code (source A) H a b z:ℂ) := by
  have he : Disk.shift z (Real.log R) = (shift z (Real.log R):ℂ) := by
    simp [Disk.shift,shift]
  rw [scalar,Disk.poly_real,Disk.q_real,he,endpoint_real,Density.code,source,polynomial]
  push_cast
  rfl

theorem scalar_holo (A H : Poly) (a b : ℝ) (hz : Disk.parameter Z) :
    AnalyticAt ℂ (scalar A H a b) Z := by
  have hp := Disk.poly_holo A Z
  have hq := Disk.q_holo A Z
  have he := (endpoint_holo H _).comp (f:=fun X => Disk.shift X (Real.log R))
    (Disk.shift_holo hz log_r)
  exact (analyticAt_const.add ((analyticAt_const.mul hp).sub (analyticAt_id.mul (hp.pow 2)))).add
    ((analyticAt_const.sub (hq.pow 2)).mul (analyticAt_const.add he))

theorem scalar_le (ht : Disk.audit A = true) (hh : short H)
    (ha : |a| ≤ 280) (hb : |b| ≤ 10^22) (hz : Disk.parameter Z) :
    ‖scalar A H a b Z‖ ≤ 10^23 := by
  have hp : ‖Disk.poly A Z‖ ≤ 2 := (Disk.poly_le ht (Disk.in_region hz)).trans (by norm_num)
  have hq := small ((Disk.q_error ht (Disk.in_region hz)).trans (by norm_num : (1:ℝ)/40 ≤ 1/25))
  have he := endpoint_le hh (Disk.shifted hz log_r).2
  have ht' : ‖2*Disk.poly A Z - Z*(Disk.poly A Z)^2‖ ≤ 8 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_ofNat]
    have hm := mul_le_mul ((Disk.small hz).trans (by norm_num : (1:ℝ)/112 ≤ 1))
      (pow_le_pow_left₀ (norm_nonneg _) hp 2) (by positivity) zero_le_one
    linarith only [hm,hp]
  have hq' : ‖1-(Disk.q A Z)^2‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_pow]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hq 2]
  have hb' : ‖(b:ℂ) + endpoint H (Disk.shift Z (Real.log R))‖ ≤ 10^22+1 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ he)
    rwa [Complex.norm_real,Real.norm_eq_abs]
  have ha' : ‖(a:ℂ)‖ ≤ 280 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  unfold scalar
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add ha' ht'))
    (mul_le_mul hq' hb' (norm_nonneg _) (by norm_num))).trans (by norm_num)

end
end VortexM2.Hol
