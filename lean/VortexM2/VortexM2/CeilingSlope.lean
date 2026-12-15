import VortexM2.CeilingCenter

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

open Wall in
theorem slope_dev (hz : z ∈ Ioo 0 1) :
    |monoExpr oldCoefficients z - Wall.P slopePoly24 z| ≤ 26/1000 := by
  have hlen : oldCoefficients.length = 24+72 := by rfl
  have htake : (oldCoefficients.take 24).length = 24 := by rfl
  have hc : (Finset.range 24).sum (fun n => ((oldCoefficients.take 24).getD n 0:ℝ)*monoTerm n z) =
      (Finset.range 24).sum (fun n => (oldCoefficients.getD n 0:ℝ)*monoTerm n z) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hh := Finset.mem_range.mp hn
    rw [List.getD_eq_getElem _ _ (show n < (oldCoefficients.take 24).length by omega),
      List.getD_eq_getElem _ _ (show n < oldCoefficients.length by omega),List.getElem_take]
  have ht : (Finset.range 72).sum (fun n => (price24 n:ℝ)) ≤ 26/1000 := by
    have he : (((List.range 72).map (price24)).sum:ℝ) ≤ 26/1000 := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr slope_check.2.2
    simp only [Rat.cast_list_sum,List.map_map,Function.comp_apply] at he
    rw [← List.sum_toFinset _ List.nodup_range,
      show (List.range 72).toFinset = Finset.range 72 by ext i; simp] at he
    exact he
  rw [slopePoly24,Arc.slope_eq,polynomial24,monoExpr,monoExpr,hlen,htake,Finset.sum_range_add,hc]
  rw [show ∀ a b : ℝ, 1-(a+b)-(1-a) = -b from by intros; ring,abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans ht)
  intro n _
  unfold price24
  push_cast
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using monoTerm_bound (24+n) hz.1 hz.2) (abs_nonneg _)

theorem slope_range (hz : z ∈ Ioo 0 1) (hu : z ≤ 1/5) :
    monoExpr oldCoefficients z ∈ Icc (0:ℝ) (156/100) := by
  have hh : z ∈ Icc 0 ((3:ℕ)/((15:ℕ):ℝ)) := ⟨hz.1.le,by norm_num; linarith⟩
  have hl := Wall.lower slope_check.1 (by decide) (by decide) hh
  have hr := Wall.upper (l := 15300) slope_check.2.1 (by decide) (by decide) hh
  norm_num at hl hr
  have he := abs_le.mp (slope_dev hz)
  constructor <;> linarith only [he.1,he.2,hl,hr]

theorem z5 (hs : s ∈ Ioc 0 (1/50)) : centerZ s ≤ 1/5 := by
  have he : Real.exp 4 ≤ 75 := by
    rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one 4).trans (by norm_num)
  have h : s ∈ Ioc 0 Real.pi := ⟨hs.1,by linarith [hs.2,Real.pi_gt_three]⟩
  apply (Wall.zbound h (show (0:ℝ) < 5 by norm_num) ?_).2
  rw [show (1:ℝ)-5 = -4 by norm_num,Real.exp_neg]
  exact le_trans (by linarith [hs.2] : 2/3*s ≤ (75:ℝ)⁻¹) (inv_anti₀ (Real.exp_pos _) he)

end
end VortexM2.Ceiling
