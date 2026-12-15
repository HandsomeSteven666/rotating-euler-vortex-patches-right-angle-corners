import VortexM2.ContactArcCheck

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical Edge
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

def minTop (m : ℕ) : ℝ := if m = 5 then 6/5 else 237/200
def Tall (m : ℕ) (d t : ℝ) := t ∈ Icc (minTop m*d) (121/100*d)

theorem tall_bounds (hd : d ∈ Arc.Inner) (ht : Tall m d t) :
    0 < t ∧ d ≤ t ∧ t+d ≤ endY ∧ t+d ≤ 8/5 := by
  have h : 1 ≤ minTop m := by unfold minTop; split <;> norm_num
  have he := (le_mul_of_one_le_left hd.1.le h).trans ht.1
  unfold endY
  exact ⟨hd.1.trans_le he,he,by linarith [hd.2,ht.2],by linarith [hd.2,ht.2]⟩

open Wall in
theorem top_local (m : ℕ) (hd : d ∈ Ioc 0 (1/100)) : Cell.top m d ≤ 121/100*d := by
  have hp := hd.1
  have h : d ∈ Ioc 0 Real.pi := ⟨hp,by linarith [hd.2,Real.pi_gt_three]⟩
  have hz := z6 h hd.2
  have hh := Wall.upper (l := 10100) (poly_checks m).2.2.1 (by decide) (by decide)
    (z := centerZ d) (by norm_num; exact hz)
  norm_num at hh
  have he := qrange ⟨hp.le,h.2⟩
  rw [Cell.top,evalU _ ⟨hp.le,h.2⟩,Wall.base,bump]
  linarith only [he.2,min_le_left d (cut (config m)),
    mul_le_mul_of_nonneg_left hh ((half_pos hp).le.trans he.1)]

open Wall in
theorem heights (m : ℕ) (hd : d ∈ Arc.Inner) :
    smallT d (Cell.bot m d) ∧ Tall m d (Cell.top m d) := by
  have hp := hd.1
  have h := Arc.phase hd
  have hu := hd.2
  have he : Real.exp 9 ≤ 10000 := by
    rw [show (9:ℝ) = (9:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_one 9).trans (by norm_num)
  have hz := zbound h (show (0:ℝ)<10 by norm_num) (by
    rw [show (1:ℝ)-10 = -9 by norm_num,Real.exp_neg,← one_div]
    exact le_trans (b := 1/10000) (by linarith) (one_div_le_one_div_of_le (Real.exp_pos _) he))
  have hx : d ∈ Ioc 0 (1/100) := ⟨hp,by linarith⟩
  have hl := Wall.upper (l := 10000) (poly_checks m).1 (by decide) (by decide)
    (z := centerZ d) (by norm_num; exact hz)
  have ht := Wall.lower (poly_checks m).2.1 (by decide) (by decide)
    (z := centerZ d) (by norm_num; exact hz)
  norm_num at hl
  have hq := qfrac hp.le (r := 9999/10000) (by linarith [Real.pi_gt_three])
  have ha := qrange ⟨hp.le,h.2⟩
  have h0 := (half_pos hp).le.trans ha.1
  have hb : bump (config m) d = d/5 := by
    rw [bump,min_eq_left (hu.trans (Wall.bounds m).range.1)]
  refine ⟨⟨(local_cone (Wall.bounds m) hx).1,?_⟩,⟨?_,top_local m hx⟩⟩
  · rw [Cell.bot,evalL _ ⟨hp.le,h.2⟩,hb,Wall.base]
    linarith only [mul_le_mul_of_nonneg_left hl h0,ha.2]
  rw [Cell.top,evalU _ ⟨hp.le,h.2⟩,hb,Wall.base]
  have ht' := mul_le_mul_of_nonneg_left ht h0
  by_cases h5 : m = 5 <;> norm_num [baseTick,minTop,h5] at ht' ⊢ <;> linarith only [ht',hq,hp]

end
end VortexM2.ContactArc
