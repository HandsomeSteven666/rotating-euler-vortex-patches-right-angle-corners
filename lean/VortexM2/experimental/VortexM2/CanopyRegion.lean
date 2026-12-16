import VortexM2.CanopyBase

open Set MeasureTheory Filter
namespace VortexM2.Canopy
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Bridge
variable {T D : ℂ} {p q : ℝ}

theorem den_low (hx : Range x) (hz : 71 ≤ Z.re) : 64 ≤ ‖den x Z‖ :=
  (high hx hz).trans (Complex.re_le_norm _)

theorem den_ne (hx : Range x) (hz : 71 ≤ Z.re) : den x Z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (den_low hx hz))

theorem disk (hx : Range x) (hz : 71 ≤ Z.re) : Disk.region (coord x Z) := by
  have hp := den_low hx hz
  have he := high hx hz
  have hu : ‖88-den x Z‖ ≤ ‖den x Z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    norm_num
    linarith only [he]
  rw [Disk.region,coord]
  have ht : 0 < ‖den x Z‖ := by linarith only [hp]
  constructor
  · rw [norm_inv,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp
  rw [show 88*(den x Z)⁻¹-1 = (88-den x Z)/den x Z by
    rw [sub_div,div_self (den_ne hx hz),div_eq_mul_inv],norm_div]
  exact ((div_le_one ht).mpr hu).trans (by norm_num)

theorem analytic (ha : Range x) (hz : 71 ≤ Z.re) (A : Wall.Poly) :
    AnalyticAt ℂ (lift A x) Z := by
  have hh : AnalyticAt ℂ decay Z :=
    (analyticAt_const.sub analyticAt_id).cexp.div analyticAt_const (by norm_num)
  have hf : AnalyticAt ℂ (factor x) Z := analyticAt_const.sub (analyticAt_const.mul hh)
  have hl : factor x Z ∈ Complex.slitPlane := Or.inl (by linarith only [side ha hz])
  have hd : AnalyticAt ℂ (den x) Z :=
    (analyticAt_id.sub analyticAt_const).sub ((analyticAt_clog hl).comp hf)
  have hc : AnalyticAt ℂ (coord x) Z := hd.inv (den_ne ha hz)
  exact analyticAt_const.mul (hf.mul ((Disk.q_holo A _).comp hc))

theorem delta_coord (ha : Range x) (hb : Range y) (hz : 71 ≤ Z.re) :
    ‖coord x Z-coord y Z‖ ≤ ‖den x Z-den y Z‖/4096 := by
  have hx := den_ne ha hz
  have hy := den_ne hb hz
  rw [coord,coord,show (den x Z)⁻¹-(den y Z)⁻¹ = (den y Z-den x Z)/(den x Z*den y Z) by
    field_simp,norm_div,norm_sub_rev,norm_mul]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num)
    (le_trans (by norm_num) (mul_le_mul (den_low ha hz) (den_low hb hz)
      (by norm_num) (norm_nonneg _)))

end
end VortexM2.Canopy
