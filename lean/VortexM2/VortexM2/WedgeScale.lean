import VortexM2.WedgeLift

open Set MeasureTheory Filter
namespace VortexM2.Wedge
open Vertical Band Source Sector
noncomputable section
variable {m : ℕ} {M d r x y t v a b k R : ℝ} {G : ℝ → ℝ}

def K : ℝ := 10000000
def R0 : ℝ := 2*Real.exp (12000*K)
def small : ℝ := 1/(10*R0^2)
def big : ℝ := 1000000

theorem K1 : 1 ≤ K := by norm_num [K]

theorem R2 : 2 ≤ R0 := by
  have h := Real.add_one_le_exp (12000*K)
  unfold R0
  linarith [K1]

theorem Rp : 0 < R0 := by linarith [R2]
theorem sp : 0 < small := by have := Rp; unfold small; positivity
theorem ss : small ≤ 1/40 := by
  have hp := Rp
  unfold small
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith [R2]

theorem small_angle (hd : d ∈ Ioc 0 Real.pi) (ht : t = small*Barrier.curve d) :
    0 < t ∧ t ≤ 1 ∧ t*R0^2 ≤ d := by
  have hu := Barrier.base ⟨hd.1.le,hd.2⟩
  have hp := hd.1
  have he : 0 < Barrier.curve d := (mul_pos Real.pi_pos hp).trans_le hu.1
  have hr := Rp
  refine ⟨by rw [ht]; exact mul_pos sp he,?_,?_⟩
  · rw [ht]
    refine (mul_le_mul ss hu.2.2 he.le (by norm_num)).trans ?_
    nlinarith [Real.pi_pos,pi4]
  rw [ht,small,show 1/(10*R0^2)*Barrier.curve d*R0^2=Barrier.curve d/10 by field_simp; ring]
  linarith only [mul_lt_mul_of_pos_right pi4 hp,hu.2.1,hp]

theorem gain_low (hd : d ∈ Ioc 0 Real.pi) (hr : r ∈ Icc 0 (d/2))
    (h0 : 0 < t) (ht : t ≤ 1) (htd : t*R0^2 ≤ d)
    (hy : y ∈ Ioc 0 (t/2)) (hk : y ≤ K*r) :
    1000*y ≤ gainA r (t-y) d := by
  have hd0 := hd.1
  have hp := Rp
  have hv : t-y ∈ Ioc 0 1 := ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have hr' : r ∈ Icc 0 (Real.pi/2) := ⟨hr.1,by linarith [hr.2,hd.2]⟩
  have ha : 0 < d/R0 := div_pos hd0 hp
  have hb : d/R0 ≤ d/2 := div_le_div_of_nonneg_left hd0.le two_pos R2
  have hc : d/2 ∈ Icc 0 Real.pi := ⟨(half_pos hd0).le,by linarith [hd.2]⟩
  have hm := gain_mono (show r ∈ Icc 0 Real.pi from ⟨hr.1,hr.2.trans hc.2⟩) hv.1
  have h1 := hm (left_mem_Icc.mpr Real.pi_pos.le) ⟨ha.le,hb.trans hc.2⟩ ha.le
  have h2 := hm hc ⟨hd0.le,hd.2⟩ (by linarith)
  rw [zero_gain] at h1
  let f (x : ℝ) := y/(12*K)*Real.log x
  have h : f (d/2)-f (d/R0) ≤ gainA r (t-y) (d/2) - gainA r (t-y) (d/R0) := by
    apply low_gain r hv.1 hb
    intro x hx
    have hx0 := ha.trans_le hx.1
    have hvx : t-y ≤ x := by
      have htx : t ≤ d/R0 := by
        rw [le_div_iff₀ hp]
        exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith [R2] : R0 ≤ R0^2) h0.le) htd
      linarith [hy.1,hx.1]
    have hsq : y*r ≤ x^2 := by
      apply le_trans _ (pow_le_pow_left₀ ha.le hx.1 2)
      rw [div_pow,le_div_iff₀ (by positivity)]
      have hh : y*R0^2 ≤ d := (mul_le_mul_of_nonneg_right (by linarith [hy.2] : y ≤ t)
        (sq_nonneg R0)).trans htd
      linarith only [mul_le_mul hh (by linarith [hr.2] : r ≤ d) hr.1 hd0.le]
    refine ⟨_,near_jump hr' ⟨hx0,by linarith [hx.2,hd.2]⟩ hv hvx hy.1.le K1 hk hsq,?_⟩
    rw [div_eq_mul_inv _ x]
    exact (Real.hasDerivAt_log hx0.ne').const_mul _
  have hs : Real.log (d/2) - Real.log (d/R0) = 12000*K := by
    rw [← Real.log_div (half_pos hd0).ne' ha.ne',show d/2/(d/R0) = R0/2 by field_simp; ring,
      R0,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.log_exp]
  have he : f (d/2)-f (d/R0) = 1000*y := by
    unfold f
    rw [← mul_sub,hs]
    have : 0 < K := by linarith [K1]
    field_simp
    ring
  linarith only [h,h1,h2,he]
#print axioms gain_low

end
end VortexM2.Wedge
