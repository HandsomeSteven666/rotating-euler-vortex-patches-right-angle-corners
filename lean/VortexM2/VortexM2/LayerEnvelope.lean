import VortexM2.LayerBands

open Set MeasureTheory Filter
namespace VortexM2.Layer
open Sector Band Vertical Source
noncomputable section
variable {m : ℕ} {d t y r s x z a b u v p q g c : ℝ} {G : ℝ → ℝ}

open Wall

theorem z_base (hd : d ∈ Ioc 0 Real.pi) :
    (4/5 ≤ d → 1/2 ≤ centerZ d) ∧ (2 ≤ d → 2/3 ≤ centerZ d) := by
  have h := centerArg_pos hd.1 hd.2
  have hh := centerZ_range hd.1 hd.2
  have hp : 0 < 1-Real.log (centerArg d) := by
    have hf := hh.1
    rw [centerZ,if_neg hd.1.ne',inv_pos] at hf
    exact hf
  rw [centerZ,if_neg hd.1.ne',← one_div]
  constructor
  · intro hl
    have hA := qmono (show 4/5 ∈ Icc (0:ℝ) Real.pi from ⟨by norm_num,hl.trans hd.2⟩) ⟨hd.1.le,hd.2⟩ hl
    have hB := qfrac (d := 4/5) (by norm_num) (r := 17/20) (by linarith [Real.pi_gt_three])
    have hx : 2/5 ≤ centerArg d := by
      rw [centerArg,le_div_iff₀ Real.pi_pos]
      linarith only [hA,hB,Real.pi_lt_d2]
    have he : -1 ≤ Real.log (centerArg d) := by
      apply (Real.le_log_iff_exp_le h).mpr
      rw [Real.exp_neg,← one_div]
      exact le_trans (b := 2/5) ((div_le_iff₀ (Real.exp_pos _)).mpr
        (by linarith [Real.exp_one_gt_d9])) hx
    rw [le_div_iff₀ hp]
    linarith
  intro hl
  have hA := qmono (show 2 ∈ Icc (0:ℝ) Real.pi from ⟨by norm_num,hl.trans hd.2⟩) ⟨hd.1.le,hd.2⟩ hl
  have hB := qfrac (d := 2) (by norm_num) (r := 2/3) (by linarith [Real.pi_gt_three])
  have hx : 2/3 ≤ centerArg d := by
    rw [centerArg,le_div_iff₀ Real.pi_pos]
    linarith only [hA,hB,Real.pi_lt_d2]
  have he : -(1/2) ≤ Real.log (centerArg d) := by
    apply (Real.le_log_iff_exp_le h).mpr
    rw [Real.exp_neg,← one_div]
    exact le_trans (b := 2/3) ((div_le_iff₀ (Real.exp_pos _)).mpr
      (by linarith [Real.add_one_le_exp (1/2)])) hx
  rw [le_div_iff₀ hp]
  linarith

def cap (a d : ℝ) := a*d*(1-7*d/44)

theorem bottom_le (m : ℕ) (hd : d ∈ Ioc 0 Real.pi) (ha : 0 ≤ a)
    (hl : Wall.P (config m).low (centerZ d) ≤ a) : Cell.bot m d ≤ cap a d := by
  have hp := hd.1
  have h : d ∈ Icc 0 Real.pi := ⟨hp.le,hd.2⟩
  have hx := (half_pos hp).le.trans (qrange h).1
  have hy : centerA d ≤ d*(1-7*d/44) := by
    unfold centerA
    apply mul_le_mul_of_nonneg_left (sub_le_sub_left _ _) hp.le
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*Real.pi)]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_d4.le hp.le,hp]
  have hb : 0 ≤ bump (config m) d :=
    div_nonneg (le_min hp.le (le_trans (by norm_num) (Wall.bounds m).range.1)) (by norm_num)
  rw [Cell.bot,evalL _ h,Wall.base,cap]
  linarith only [mul_le_mul_of_nonneg_left hl hx,mul_le_mul_of_nonneg_left hy ha,hb]

theorem three_caps (m : ℕ) (hd : d ∈ Ioc 0 Real.pi) :
    Cell.bot m d ≤ cap 1 d ∧ (4/5 ≤ d → Cell.bot m d ≤ cap (9/10) d) ∧
      (2 ≤ d → Cell.bot m d ≤ cap (17/20) d) := by
  have z := centerZ_range hd.1 hd.2
  obtain ⟨hl,h1,h2⟩ := low_value m ⟨z.1.le,z.2⟩
  exact ⟨bottom_le m hd (by norm_num) hl,
    fun h => bottom_le m hd (by norm_num) (h1 ((z_base hd).1 h)),
    fun h => bottom_le m hd (by norm_num) (h2 ((z_base hd).2 h))⟩

end
end VortexM2.Layer
