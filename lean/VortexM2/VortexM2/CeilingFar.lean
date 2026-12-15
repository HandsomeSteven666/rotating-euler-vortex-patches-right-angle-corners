import VortexM2.CeilingGap

open Set MeasureTheory Filter
namespace VortexM2.Ceiling
open Sector Scalar
noncomputable section
variable {d t y s r a b v x z u p q k w : ℝ}

theorem far (hd : d ∈ Zone) (hs : Regular d s) (hl : 1/4 < s) :
    0 ≤ weight 2 (old s)*Tip.delta d (old d) s (old s) := by
  have ht := (old_bounds (phase hd)).1.1
  have hu : old d ≤ 134/10000 := by linarith [(zone_box hd).2,hd.2]
  have h1 : 1/4 ≤ old s := (le_min hl.le (by linarith [Real.pi_gt_three] :
    1/4 ≤ Real.pi/2)).trans (minimum hs.1)
  have h2 : Real.cosh (old s) ≤ 29 := by
    obtain ⟨hy,_,hy'⟩ := Corner.size hs.1
    have he := Real.exp_le_exp.mpr (show old s ≤ (4:ℕ)*1 by norm_num;linarith)
    rw [Real.exp_nat_mul] at he
    rw [Real.cosh_eq]
    linarith only [he,pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one 4,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)]
  have h3 : Tip.err d (old d) (old s) ≤ old s*old d := by
    have h4 := Tip.cosh_small (z := old d) ⟨ht.le,by linarith⟩
    unfold Tip.err
    linarith only [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr (Real.one_le_cosh (old d))),
      h4,mul_le_mul_of_nonneg_right hu ht.le,pow_le_pow_left₀ hd.1.le (zone_box hd).1 2,
      mul_le_mul_of_nonneg_right h1 ht.le,ht,one_sub_cos_le_quad d]
  have h := surplus hd hs (Corner.size hs.1).1 ht.le h3
  have hn := rate_den hs.1 (old s)
  apply mul_nonneg (Vertical.wpos _ _).le
  exact nonneg_of_mul_nonneg_right ((add_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr h3)) (sq_nonneg _)).trans h) (sq_pos_of_pos hn)

def base (d s : ℝ) := 2*old d * Real.exp (-(2*s))

theorem base_le (hd : d ∈ Zone) (hs : s ∈ Ioc 0 Real.pi) :
    base d s ≤ weight 2 (old s)*(2*old d) := by
  have hp := (old_bounds (phase hd)).1.1
  rw [base,weight_two,mul_comm (Real.exp (-(old s)))]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (Corner.size hs).2.1))
    (by positivity)

theorem base_int (hd : d ∈ Zone) :
    Integrable (base d) phaseMeasure ∧
    99/100*old d ≤ ∫ s, base d s ∂phaseMeasure := by
  have hp := (old_bounds (phase hd)).1.1
  have hc : Continuous (base d) := by unfold base; fun_prop
  let f (s : ℝ) := -(old d)*Real.exp (-(2*s))
  have hf (s : ℝ) : HasDerivAt f (base d s) s := by
    convert ((((hasDerivAt_id' s).const_mul 2).neg.exp).const_mul (-(old d))) using 1
    unfold base
    ring
  have he : Real.exp (-(2*Real.pi)) ≤ 1/100 := by
    rw [Real.exp_neg,one_div]
    refine inv_anti₀ (by norm_num) ?_
    apply le_trans _ (Real.exp_le_exp.mpr
      (show (5:ℕ)*1 ≤ (2:ℝ)*Real.pi by norm_num;linarith [Real.pi_gt_three]))
    rw [Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Tip.exp1 5)
  have i := hc.intervalIntegrable (μ := volume) 0 Real.pi
  refine ⟨i.1,?_⟩
  rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s) i]
  unfold f
  rw [mul_zero,neg_zero,Real.exp_zero]
  linarith only [mul_le_mul_of_nonneg_left he hp.le]

end
end VortexM2.Ceiling
