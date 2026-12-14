import VortexM2.WallCone
import VortexM2.EndpointTailM5To8

open Set
namespace VortexM2.Wall
noncomputable section
variable {w : Pair} {d : ℝ}

theorem arg (hd : d ∈ Ioc 0 Real.pi) : 0 < centerArg d ∧ centerArg d ≤ (2/3)*d := by
  refine ⟨centerArg_pos hd.1 hd.2,?_⟩
  rw [centerArg,div_le_iff₀ Real.pi_pos]
  nlinarith [(qrange ⟨hd.1.le,hd.2⟩).2,Real.pi_gt_three,hd.1]

theorem zbound (hd : d ∈ Ioc 0 Real.pi) {a : ℝ} (ha : 0 < a)
    (he : (2/3)*d ≤ Real.exp (1-a)) : centerZ d ∈ Icc 0 (1/a) := by
  have hu := (Real.log_le_iff_le_exp (arg hd).1).mpr ((arg hd).2.trans he)
  refine ⟨(centerZ_range hd.1 hd.2).1.le,?_⟩
  rw [centerZ,if_neg hd.1.ne',← one_div]
  exact one_div_le_one_div_of_le ha (by linarith)

theorem exp_one : Real.exp 1 ≤ 68/25 := by
  have h := Real.exp_bound' (x := (1:ℝ)) zero_le_one le_rfl (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem z8 (hd : d ∈ Ioc 0 Real.pi) (ht : d ≤ 1/800) :
    centerZ d ∈ Icc 0 (1/8) := by
  apply zbound hd (by norm_num)
  have he := pow_le_pow_left₀ (Real.exp_pos _).le exp_one 7
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  rw [show (1:ℝ)-8 = -7 by norm_num,Real.exp_neg]
  refine le_trans (b := 1/1200) (by linarith) ?_
  rw [one_div]
  exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr (by linarith)

theorem z6 (hd : d ∈ Ioc 0 Real.pi) (ht : d ≤ 1/100) :
    centerZ d ∈ Icc 0 (1/6) := by
  apply zbound hd (by norm_num)
  have he := pow_le_pow_left₀ (Real.exp_pos _).le exp_one 5
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  rw [show (1:ℝ)-6 = -5 by norm_num,Real.exp_neg]
  refine le_trans (b := 1/150) (by linarith) ?_
  rw [one_div]
  exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr (by linarith)

theorem local_cone (hw : Bounds w) (hd : d ∈ Ioc 0 (1/100)) :
    (37/50)*d ≤ L w d ∧ U w d ≤ (63/50)*d := by
  have hp := hd.1
  have hd' : d ∈ Ioc 0 Real.pi := ⟨hp,by linarith [Real.pi_gt_three,hd.2]⟩
  have ha := qrange ⟨hp.le,hd'.2⟩
  have h0 := ((half_pos hp).trans_le ha.1).le
  have hz := z6 hd' hd.2
  have hc := mul_le_mul_of_nonneg_left (hw.localU _ hz) h0
  rw [evalL w ⟨hp.le,hd'.2⟩,evalU w ⟨hp.le,hd'.2⟩,base,base,bump]
  refine ⟨?_,by linarith [ha.2,min_le_left d (cut w)]⟩
  rcases le_total d (1/800) with h8|h8
  · have hq := qfrac hp.le (r := 9997/10000) (by linarith [Real.pi_gt_three])
    linarith [mul_le_mul_of_nonneg_left (hw.tip _ (z8 hd' h8)) h0,min_le_left d (cut w)]
  have hq := qfrac hp.le (r := 99/100) (by linarith [Real.pi_gt_three,hd.2])
  linarith [mul_le_mul_of_nonneg_left (hw.localL _ hz) h0,(min_le_right d (cut w)).trans hw.range.2]

theorem tail_small : Real.exp (-20) ≤ 1/10000 :=
  ((Real.exp_le_exp.mpr (by norm_num : (-20:ℝ) ≤ -10)).trans exp_neg_ten_lt_inv_20000.le).trans
    (by norm_num)

theorem targets (hw : Bounds w) (hd : d ∈ Ioc 0 (Real.exp (-20))) :
    L w d ∈ Icc ((37/50)*d) ((4/5)*d) ∧
    U w d ∈ Icc ((119/100)*d) ((63/50)*d) := by
  have hp := hd.1
  have h4 := hd.2.trans tail_small
  have hπ : d ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hz := zbound (d := d) ⟨hp,hπ⟩ (show (0:ℝ)<20 by norm_num)
    ((show (2/3)*d ≤ d by linarith).trans (hd.2.trans (Real.exp_le_exp.mpr (by norm_num))))
  have hq := qfrac hp.le (r := 999/1000) (by linarith [Real.pi_gt_three])
  have hb : bump w d = d/5 := by rw [bump,min_eq_left (h4.trans hw.range.1)]
  have hc := local_cone hw (d := d) ⟨hp,by linarith⟩
  have h0 : 0 ≤ centerA d := by linarith
  refine ⟨⟨hc.1,?_⟩,⟨?_,hc.2⟩⟩
  · rw [evalL w ⟨hp.le,hπ⟩,hb,base]
    linarith [mul_le_mul_of_nonneg_left (hw.targetL _ hz) h0,(qrange ⟨hp.le,hπ⟩).2]
  · rw [evalU w ⟨hp.le,hπ⟩,hb,base]
    linarith [mul_le_mul_of_nonneg_left (hw.targetU _ hz) h0]

#print axioms targets
end
end VortexM2.Wall
