import VortexM2.EdgeDebit

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

def Zone := Ioc (0:ℝ) (1/50000000)
theorem small_phase (hd : d ∈ Zone) : d ∈ Ioc 0 Real.pi :=
  ⟨hd.1,by linarith [hd.2,Real.pi_gt_three]⟩

theorem inside (hd : d ∈ Cell.Tiny) : d ∈ Zone := by
  refine ⟨hd.1,hd.2.trans ?_⟩
  rw [show (-20:ℝ) = -10 + -10 by norm_num, Real.exp_add]
  nlinarith [exp_neg_ten_lt_inv_20000,Real.exp_pos (-10)]

open Wall in
theorem checks (m : ℕ) :
    test (mul (-1) (config m).low) (-10000*tick) 18 0 = true ∧
    scan (config m).high (9920*tick) 72 4 = true := by
  unfold config
  split
  · constructor <;> decide +kernel
  split
  · constructor <;> decide +kernel
  split <;> constructor <;> decide +kernel

open Wall in
theorem targets (m : ℕ) (hd : d ∈ Zone) :
    Cell.bot m d ∈ Icc (37/50*d) (4/5*d) ∧ Cell.top m d ∈ Icc (119/100*d) (63/50*d) := by
  have hw := Wall.bounds m
  have hp := hd.1
  have h4 := hd.2
  have hπ := (small_phase hd).2
  have he : Real.exp 17 ≤ 30000000 := by
    rw [show (17:ℝ) = (17:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one _).trans (by norm_num)
  have hz := zbound (small_phase hd) (show (0:ℝ)<18 by norm_num) (by
    rw [show (1:ℝ)-18 = -17 by norm_num,Real.exp_neg,← one_div]
    exact le_trans (b := 1/30000000) (by linarith) (one_div_le_one_div_of_le (Real.exp_pos _) he))
  have hl : P (config m).low (centerZ d) ≤ 1 := by
    have hh := test_ok (checks m).1 (by decide) (z := centerZ d) (by norm_num; exact hz)
    rw [Wall.P,div_le_iff₀ pos_unit]
    norm_num [mul_val,unit,tick] at hh ⊢
    linarith
  have hu : 992/1000 ≤ P (config m).high (centerZ d) := by
    have hh := scan_ok (checks m).2 (by decide) (by decide) (z := centerZ d) (by norm_num; exact hz)
    rw [Wall.P,le_div_iff₀ pos_unit]
    norm_num [unit,tick] at hh ⊢
    linarith
  have hq := qfrac hp.le (r := 999/1000) (by linarith [Real.pi_gt_three])
  have hb : bump (config m) d = d/5 := by
    rw [bump,min_eq_left (by linarith [hw.range.1] : d ≤ cut (config m))]
  have hc := local_cone hw (d := d) ⟨hp,by linarith⟩
  have h0 : 0 ≤ centerA d := by linarith
  refine ⟨⟨hc.1,?_⟩,⟨?_,hc.2⟩⟩
  · rw [Cell.bot,evalL _ ⟨hp.le,hπ⟩,hb,Wall.base]
    linarith [mul_le_mul_of_nonneg_left hl h0,(qrange ⟨hp.le,hπ⟩).2]
  · rw [Cell.top,evalU _ ⟨hp.le,hπ⟩,hb,Wall.base]
    linarith [mul_le_mul_of_nonneg_left hu h0]

end
end VortexM2.Edge
