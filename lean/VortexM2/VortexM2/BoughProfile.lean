import VortexM2.BoughAudit

open Set MeasureTheory Filter
namespace VortexM2.Bough
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Wall (Poly)
open Disk (value value_real value_holo)
open Density (decode)
open Bridge
theorem value_le (A : Poly) (hx : ‖X‖ ≤ 1) : ‖value A X‖ ≤ (weight A:ℝ) := by
  induction A with
  | nil => simp [value,weight]
  | cons a A ih =>
    rw [value,weight,Int.cast_add,
      Int.cast_natCast,Int.cast_natAbs,Int.cast_abs]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simp
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans ih

theorem value_diff (A : Poly) (hx : ‖X‖ ≤ 1) (hz : ‖Z‖ ≤ 1) :
    ‖value A X - value A Z‖ ≤ (slope A:ℝ)*‖X-Z‖ := by
  induction A with
  | nil => simp [value,slope]
  | cons a A ih =>
    rw [value,value,add_sub_add_left_eq_sub,slope,Int.cast_add,
      show X * value A X - Z * value A Z =
        value A X * (X-Z) + Z * (value A X-value A Z) by ring,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (value_le _ hx) (norm_nonneg _)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans ih

def region (Z : ℂ) : Prop := ‖Z‖ ≤ 1/8 ∧ ‖16*Z-1‖ ≤ 1
def poly (A : Poly) (Z : ℂ) : ℂ := value (coeff A) (16*Z-1)/(base A:ℂ)
def q (A : Poly) (Z : ℂ) : ℂ := 1-Z*poly A Z

theorem poly_real (A : Poly) (z : ℝ) :
    poly A z = (centerPolynomial (decode A) z : ℂ) := by
  have hd := base_pos A
  have hp : (base A:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [poly,show (16:ℂ)*z-1 = (coord z:ℂ) by simp [coord],
    value_real,coeff_val,Complex.ofReal_mul,Complex.ofReal_intCast,mul_div_cancel_left₀ _ hp]

theorem poly_holo (A : Poly) (Z : ℂ) : AnalyticAt ℂ (poly A) Z := by
  have h : AnalyticAt ℂ (fun X : ℂ => 16*X-1) Z :=
    (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  have hp : (base A:ℂ) ≠ 0 := by exact_mod_cast (base_pos A).ne'
  exact ((value_holo (coeff A) (16*Z-1)).comp (f:=fun X : ℂ => 16*X-1) h).div analyticAt_const hp

theorem q_holo (A : Poly) (Z : ℂ) : AnalyticAt ℂ (q A) Z :=
  analyticAt_const.sub (analyticAt_id.mul (poly_holo A Z))

theorem norm_base (A : Poly) : ‖(base A:ℂ)‖ = (base A:ℝ) := by
  rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (base_pos A)]

theorem poly_le (ht : audit A = true) (hz : region Z) : ‖poly A Z‖ ≤ 15/8 := by
  have hg : 8*(weight (coeff A):ℝ) ≤ 15*(base A:ℝ) := by exact_mod_cast (audited ht).1
  rw [poly,norm_div,norm_base,div_le_iff₀ (base_pos A)]
  exact (value_le _ hz.2).trans (by linarith only [hg])

theorem poly_diff (ht : audit A = true) (hx : region X) (hz : region Z) :
    ‖poly A X - poly A Z‖ ≤ 12*‖X-Z‖ := by
  have hg : 4*(slope (coeff A):ℝ) ≤ 3*(base A:ℝ) := by exact_mod_cast (audited ht).2
  rw [poly,poly,← sub_div,norm_div,norm_base,div_le_iff₀ (base_pos A)]
  refine (value_diff _ hx.2 hz.2).trans ?_
  rw [sub_sub_sub_cancel_right,← mul_sub,norm_mul,Complex.norm_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hg (norm_nonneg (X-Z))]

theorem q_error (ht : audit A = true) (hz : region Z) : ‖q A Z - 1‖ ≤ 15/64 := by
  rw [q,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul]
  exact (mul_le_mul hz.1 (poly_le ht hz) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem q_diff (ht : audit A = true) (hx : region X) (hz : region Z) :
    ‖q A X - q A Z‖ ≤ 27/8*‖X-Z‖ := by
  rw [q,q,show (1:ℂ)-X*poly A X-(1-Z*poly A Z) =
    -((X-Z)*poly A X+Z*(poly A X - poly A Z)) by ring,norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (poly_le ht hx) (norm_nonneg _))
    (mul_le_mul hz.1 (poly_diff ht hx hz) (norm_nonneg _) (by norm_num))).trans ?_
  linarith only [norm_nonneg (X-Z)]

end
end VortexM2.Bough
