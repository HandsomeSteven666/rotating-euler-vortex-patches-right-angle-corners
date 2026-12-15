import VortexM2.SharpMargin

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

abbrev Short := Ioc (0:ℝ) (1/8000)

theorem small (hd : d ∈ Short) : d ∈ Span := ⟨hd.1,by linarith [hd.2]⟩

theorem short_log (hd : d ∈ Short) (ht : High d t) :
    388/100 ≤ Real.log (endY/t) ∧ Real.log (t/d) ≤ 191/1000 := by
  have hp := hd.1
  have h0 := (bounds (small hd) ht).1
  have he : 0 < endY := by norm_num [endY]
  constructor
  · apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have h : Real.exp (88/100) ≤ 242/100 := by
      have hw := Real.exp_bound' (x := (88/100:ℝ)) (by norm_num) (by norm_num) (n := 7) (by norm_num)
      norm_num [Finset.sum_range_succ,Nat.factorial] at hw
      linarith
    rw [show (388/100:ℝ)=(3:ℕ)*1+88/100 by norm_num,Real.exp_add,Real.exp_nat_mul]
    apply (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Wall.exp_one 3)
      h (Real.exp_pos _).le (by positivity)).trans
    rw [le_div_iff₀ h0,endY]
    linarith [hd.2,ht.2]
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 191/1000) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact ((div_le_iff₀ hp).mpr ht.2).trans (by linarith)

theorem short_cost (hd : d ∈ Short) (ht : High d t) :
    27/10*d^3/(endY-t) ≤ 47/1000*d^2 := by
  have ha : 0 < endY-t := by unfold endY; linarith [hd.2,ht.2]
  rw [div_le_iff₀ ha]
  have h : 27/10*d ≤ 47/1000*(endY-t) := by unfold endY; linarith [hd.2,ht.2]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg d)]

theorem upper_short (hm : 5 ≤ m) (hu : m ≤ 8) (hg : G ∈ Cell.band m)
    (hd : d ∈ Short) (ht : High d t) (hk : 4*(31416/10000)*(2/3) ≤ k*m) :
    4*Real.pi*H m G d t ≤
      8075/1000*d^2 - (minMass m+94/300+13/100+3198/1000+94/100*(388/100)-k)*t^2
        + 3198/1000*d^2 := by
  have hp := hd.1
  have ht0 := (bounds (small hd) ht).1
  have h := upper hm hg (small hd) ht
  have hf := flux_adjust hm hu hg ht0 hk
  have hn : 0 ≤ 94/100*t^2-d^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) ht.1 2,sq_nonneg d]
  obtain ⟨a,b⟩ := short_log hd ht
  unfold value at h
  have he : 0 ≤ t/endY*d^2 := by unfold endY; positivity
  linarith only [h,hf,mul_le_mul_of_nonneg_left a hn,
    mul_le_mul_of_nonneg_right b (sq_nonneg d),short_cost hd ht,he]

end
end VortexM2.Sharp
