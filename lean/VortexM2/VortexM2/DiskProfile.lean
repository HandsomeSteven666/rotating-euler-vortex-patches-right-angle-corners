import VortexM2.DiskNorm

open Set MeasureTheory Filter
namespace VortexM2.Disk
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {G P : ℝ → ℝ} {Y M : ℝ} {A H : Poly} {X Z V T : ℂ}

open Density

def region (Z : ℂ) : Prop := ‖Z‖ ≤ 1/64 ∧ ‖88*Z-1‖ ≤ 2
def poly (A : Poly) (Z : ℂ) : ℂ := value (coeff A) (88*Z-1)/(base A:ℂ)
def q (A : Poly) (Z : ℂ) : ℂ := 1-Z*poly A Z

theorem poly_real (A : Poly) (z : ℝ) :
    poly A z = (centerPolynomial (decode A) z : ℂ) := by
  have hd := base_pos A
  have hp : (base A:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [poly,show (88:ℂ)*z-1 = (coord z:ℂ) by simp [coord],
    value_real,coeff_val,Complex.ofReal_mul,Complex.ofReal_intCast,mul_div_cancel_left₀ _ hp]

theorem poly_holo (A : Poly) (Z : ℂ) : AnalyticAt ℂ (poly A) Z := by
  have h : AnalyticAt ℂ (fun X : ℂ => 88*X-1) Z :=
    (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  have hp : (base A:ℂ) ≠ 0 := by exact_mod_cast (base_pos A).ne'
  exact ((value_holo (coeff A) (88*Z-1)).comp (f:=fun X : ℂ => 88*X-1) h).div analyticAt_const hp

theorem q_holo (A : Poly) (Z : ℂ) : AnalyticAt ℂ (q A) Z :=
  analyticAt_const.sub (analyticAt_id.mul (poly_holo A Z))

theorem norm_base (A : Poly) : ‖(base A:ℂ)‖ = (base A:ℝ) := by
  rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (base_pos A)]

theorem poly_le (ht : audit A = true) (hz : region Z) : ‖poly A Z‖ ≤ 3/2 := by
  have hg : 2*(weight (coeff A):ℝ) ≤ 3*(base A:ℝ) := by exact_mod_cast (audited ht).1
  rw [poly,norm_div,norm_base,div_le_iff₀ (base_pos A)]
  exact (value_le _ hz.2).trans (by linarith only [hg])

theorem poly_diff (ht : audit A = true) (hx : region X) (hz : region Z) :
    ‖poly A X - poly A Z‖ ≤ 4*‖X-Z‖ := by
  have hg : 22*(slope (coeff A):ℝ) ≤ (base A:ℝ) := by exact_mod_cast (audited ht).2
  rw [poly,poly,← sub_div,norm_div,norm_base,div_le_iff₀ (base_pos A)]
  refine (value_diff _ hx.2 hz.2).trans ?_
  rw [sub_sub_sub_cancel_right,← mul_sub,norm_mul,Complex.norm_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hg (norm_nonneg (X-Z))]

end
end VortexM2.Disk
