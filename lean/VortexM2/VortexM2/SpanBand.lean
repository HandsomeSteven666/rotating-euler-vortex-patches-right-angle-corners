import VortexM2.AxisDeposit
import VortexM2.CeilingWeight

open Set MeasureTheory Filter
namespace VortexM2.Span
noncomputable section
open Sector Axis
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

abbrev range := Ioc (0:ℝ) ((2:ℝ)^(-32:ℤ))
abbrev wide := Ioc (0:ℝ) ((2:ℝ)^(-31:ℤ))

theorem expand (hd : d ∈ range) (hs : s ∈ Ioc 0 (2*d)) : s ∈ wide :=
  ⟨hs.1,hs.2.trans ((mul_le_mul_of_nonneg_left hd.2 two_pos.le).trans_eq (by norm_num))⟩

theorem include_range (hd : d ∈ range) : d ∈ wide := expand hd ⟨hd.1,by linarith [hd.1]⟩
theorem small (hd : d ∈ wide) : d ≤ 1/1000000 := hd.2.trans (by norm_num)
theorem phase (hd : d ∈ wide) : d ∈ Ioc 0 Real.pi := ⟨hd.1,by linarith [small hd,Real.pi_gt_three]⟩

theorem log_low (hd : d ∈ range) : 24 ≤ endpointWeight d := by
  have hh := Real.log_le_log hd.1 hd.2
  rw [Real.log_zpow] at hh
  push_cast at hh
  have he := (Real.le_log_iff_exp_le Real.pi_pos).mpr
    (Wall.exp_one.trans (by linarith [Real.pi_gt_three] : (68:ℝ)/25 ≤ Real.pi))
  rw [endpointWeight,Real.log_div Real.pi_pos.ne' hd.1.ne']
  linarith only [hh,he,Real.log_two_gt_d9]

theorem z_le (hd : d ∈ wide) : centerZ d ∈ Icc 0 (1/22) := by
  have he := Real.log_le_log hd.1 hd.2
  rw [Real.log_zpow] at he
  push_cast at he
  have ha := (Wall.arg (phase hd)).2.trans (by linarith [hd.1] : (2:ℝ)/3*d ≤ d)
  have hb := (Real.log_le_log (Wall.arg (phase hd)).1 ha).trans he
  refine ⟨(centerZ_range hd.1 (phase hd).2).1.le,?_⟩
  rw [centerZ,if_neg hd.1.ne',← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hb,Real.log_two_gt_d9])

set_option maxRecDepth 4096 in
theorem poly_ok : Wall.scan (Wall.mul (-1) Ceiling.poly) (-10690*Wall.tick) 88 4 = true :=
  by decide +kernel

theorem target2 (hd : d ∈ wide) : Target d (Scalar.old d) := by
  have hx := phase hd
  have hz := z_le hd
  have hp := Wall.upper poly_ok (l:=10690) (by decide) (by decide)
    (z:=centerZ d) ⟨hz.1,by norm_num; linarith [hz.2]⟩
  norm_num at hp
  have he := (abs_le.mp (Ceiling.err (z:=centerZ d) ⟨hz.1,by linarith [hz.2]⟩)).2
  have hh : 1-centerZ d*centerPolynomial oldCoefficients (centerZ d) ≤ 107/100 := by
    linarith only [hp,he,hz.2]
  have ha := Wall.qrange (Ioc_subset_Icc_self hx)
  refine ⟨⟨hd.1,small hd⟩,Corner.short ⟨hd.1,by linarith [small hd]⟩,?_⟩
  rw [Corner.value hx]
  linarith only [mul_le_mul_of_nonneg_left hh ((half_pos hd.1).le.trans ha.1),ha.2]

theorem target3 (hd : d ∈ wide) : Target d (Solo.F d) := by
  have hx := phase hd
  have hz := z_le hd
  have hp := weighted_abs_tail Low.c3 0 hz.1 (centerZ_range hd.1 hx.2).2
  rw [QPoly.eval_weightedCheb] at hp
  simp only [zero_add,centerPolynomial] at hp
  have hu : |centerPolynomial Low.c3 (centerZ d)| ≤ 3/5 :=
    hp.trans ((Rat.cast_le (K:=ℝ) |>.mpr (show (Low.c3.map abs).sum ≤ 3/5 from Low.c3_sum)).trans_eq
      (by norm_num))
  have he : 1-centerZ d*centerPolynomial Low.c3 (centerZ d) ≤ 107/100 := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hz.1,hz.2]
  have ha := Wall.qrange (Ioc_subset_Icc_self hx)
  refine ⟨⟨hd.1,small hd⟩,(source3 _ hx).short (by linarith [small hd]),?_⟩
  change Low.graph Low.c3 0 d ≤ _
  rw [Arc.value _ (Ioc_subset_Icc_self hx)]
  linarith only [mul_le_mul_of_nonneg_left he ((half_pos hd.1).le.trans ha.1),ha.2]

end
end VortexM2.Span
