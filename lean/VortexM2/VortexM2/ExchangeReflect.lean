import VortexM2.ExchangeOrigin

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open Clip

theorem reflected_at_zero (hs : s ∈ Ioc 0 Real.pi) (hr : 0 < r) (ht : Regular s t)
    (x y : ℝ) :
    drop r (kernelDplus s x t y) ≤ toll s r (2*Real.pi-t) + toll s r (-t) := by
  have he : 2*Real.pi-t ≠ s := fun h => ht.2.2 (by linarith only [h])
  have hn : -t ≠ s := by linarith only [ht.1.1,hs.1]
  rcases le_total (t+s) Real.pi with h|h
  · have hv := kernelN_angular_minorant (s:=t+s) (y:=x-y)
      (show |t+s| ≤ Real.pi by rw [abs_of_pos (add_pos ht.1.1 hs.1)]; exact h)
    have hu : limit (-t-s) ≤ kernelDplus s x t y := by
      rw [show -t-s = -(t+s) by ring,limit,neg_sq]
      exact hv
    refine (drop_le hr hn hu).trans (le_add_of_nonneg_left ?_)
    rw [toll_eq hr he]
    exact mul_nonneg two_pos.le (le_max_left _ _)
  have hu : limit (2*Real.pi-t-s) ≤ kernelDplus s x t y := by
    have hp : |2*Real.pi-t-s| ≤ Real.pi := abs_le.mpr
      ⟨by linarith only [ht.1.2,hs.2,Real.pi_pos],by linarith only [h]⟩
    have hx := kernelN_angular_minorant (y:=x-y) hp
    rw [kernelN,show 2*Real.pi-t-s = 2*Real.pi-(t+s) by ring,Real.cos_two_pi_sub] at hx
    rw [show 2*Real.pi-t-s = 2*Real.pi-(t+s) by ring]
    exact hx
  refine (drop_le hr he hu).trans (le_add_of_nonneg_right ?_)
  rw [toll_eq hr hn]
  exact mul_nonneg two_pos.le (le_max_left _ _)

theorem support (hs : s ∈ Ioc 0 Real.pi) (hr : 0 < r) (ht : Regular s t) (x y : ℝ) :
    excess s r x t y ∈ Icc 0 (cover s r t) ∧
    (|t-s| ≤ r ∨ excess s r x t y = 0) := by
  have hh := direct (Ioc_subset_Icc_self hs) ht x y
  have hp : 0 < limit (t-s) := mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.2.1))
  have hm := hp.trans_le hh.1
  refine ⟨⟨add_nonneg (drop_pos r hm) (drop_pos r (hm.trans_le hh.2)),?_⟩,?_⟩
  · rw [cover,fee,add_assoc]
    exact add_le_add (drop_le hr ht.2.1 hh.1) (reflected_at_zero hs hr ht x y)
  rcases le_total |t-s| r with h|h
  · exact Or.inl h
  have he := (limit_mono hr.le h).trans hh.1
  exact Or.inr (by rw [excess,drop_zero he,drop_zero (he.trans hh.2),add_zero])

end
end VortexM2.Exchange
