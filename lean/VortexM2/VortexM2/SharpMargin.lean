import VortexM2.SharpCombine

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem log_top (hd : d ∈ Span) (ht : High d t) (hu : t ≤ 119/100*d) :
    18/10 ≤ Real.log (endY/t) ∧ Real.log (t/d) ≤ 174/1000 := by
  have hp := hd.1
  have h0 := (bounds hd ht).1
  have he : 0 < endY := by norm_num [endY]
  constructor
  · apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have h : Real.exp (8/10) ≤ 224/100 := by
      have hw := Real.exp_bound' (x := (8/10:ℝ)) (by norm_num) (by norm_num) (n := 6) (by norm_num)
      norm_num [Finset.sum_range_succ,Nat.factorial] at hw
      linarith
    rw [show (18/10:ℝ)=1+8/10 by norm_num,Real.exp_add]
    apply (mul_le_mul Wall.exp_one h (Real.exp_pos _).le (by norm_num)).trans
    rw [le_div_iff₀ h0,endY]
    linarith [hd.2]
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 174/1000) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact ((div_le_iff₀ hp).mpr hu).trans (by linarith)

theorem flux_adjust (hm : 5 ≤ m) (hu : m ≤ 8) (hg : G ∈ Cell.band m) (ht : 0 < t)
    (hk : 4*(31416/10000)*(2/3) ≤ k*m) :
    4*Real.pi*((t-height m t)*flux m G) ≤ k*t^2 := by
  have hf := Flow.all_profiles hm hu hg
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hb := Vertical.rate_pos (by omega : 1 ≤ m)
  have h : t-height m t ≤ t^2/m := by
    rw [height,weight,neg_mul]
    apply (hb_linear_gap_bounds hb ht).2.trans
    apply le_of_eq
    field_simp
    ring
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul h hf.2 hf.1.le (by positivity))
    Real.pi_pos.le
  have ht' : (t^2/m)*(2/3) ≥ 0 := by positivity
  apply le_trans (b := 4*(31416/10000)*((t^2/m)*(2/3)))
  · linarith only [hh,mul_le_mul_of_nonneg_right Real.pi_lt_d4.le ht']
  rw [← mul_div_right_comm,← mul_div_assoc,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg t)]

theorem fee8 (hd : d ∈ Span) (hl : 118/100*d ≤ t) (hu : t ≤ 119/100*d) :
    27/10*d^3/(endY-t) - t/endY*d^2 ≤ 277/1000*d^2 := by
  have ha : 0 < endY-t := by unfold endY; linarith [hd.2]
  have h : 27/10*d^3/(endY-t) ≤ (100/23)*100*d^3 := by
    rw [div_le_iff₀ ha]
    have hh : 27/10 ≤ 100/23*100*(endY-t) := by unfold endY; linarith [hd.2]
    linarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg hd.1.le 3)]
  unfold endY at *
  linarith only [h,mul_le_mul_of_nonneg_right hl (sq_nonneg d),
    mul_le_mul_of_nonneg_right hd.2 (sq_nonneg d),sq_nonneg d]

theorem upper8 (hg : G ∈ Cell.band 8) (hd : d ∈ Span)
    (hl : 118/100*d ≤ t) (hu : t ≤ 119/100*d) :
    4*Real.pi*H 8 G d t < -(1/100)*d^2 := by
  have hp := hd.1
  have ht : High d t := ⟨by linarith,by linarith⟩
  have h := upper (by decide) hg hd ht
  have hf := flux_adjust (k := 1048/1000) (by decide) (by decide) hg
    (bounds hd ht).1 (by norm_num)
  have hq := pow_le_pow_left₀ (by positivity : 0 ≤ 118/100*d) hl 2
  have hn : 0 ≤ 94/100*t^2-d^2 := by linarith only [hq,sq_nonneg d]
  obtain ⟨a,b⟩ := log_top hd ht hu
  rw [value,minMass,if_neg (by decide : (8:ℕ) ≠ 5)] at h
  linarith only [h,hf,hq,mul_le_mul_of_nonneg_left a hn,
    mul_le_mul_of_nonneg_right b (sq_nonneg d),fee8 hd hl hu,sq_pos_of_pos hp]

#print axioms upper8

end
end VortexM2.Sharp
