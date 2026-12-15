import VortexM2.PoleCoordinate

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def lo (x : ℝ) := 925/1000+74/1000*x^2
def hi (x : ℝ) := 927/1000+112/1000*x^2
abbrev center := graph c4 0

theorem shape (hs : s ∈ Ioc 0 Real.pi) :
    center s ∈ Icc (centerA s * lo (coord s)) (centerA s * hi (coord s)) := by
  have hz := centerZ_range hs.1 hs.2
  have hp := hz.1
  have he := abs_le.mp (Arc.tail_value Arc.tail4 ⟨hz.1.le,hz.2⟩)
  have hh := (half_pos hs.1).le.trans (Wall.qrange ⟨hs.1.le,hs.2⟩).1
  unfold center
  rw [Arc.value _ ⟨hs.1.le,hs.2⟩]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hh
    unfold lo
    rcases le_or_gt (centerZ s) (1/3) with h|h
    · have hx := limits ⟨hs.1.le,hs.2⟩
      linarith only [Arc.shape4.tip _ ⟨hp.le,h⟩,pow_le_pow_left₀ hx.1 hx.2 2]
    have hc := Layer.cells_ok (l := 0) (by decide) (by decide) bottom_ok (z := centerZ s)
      ⟨by norm_num; linarith,by norm_num; linarith only [hz.2]⟩
    norm_num at hc
    have hq := bottom_eval hc
    have ha : 0 < 1+centerZ s := by positivity
    apply le_of_mul_le_mul_right _ ha
    unfold c4
    linarith only [hq,low_coord hs,mul_le_mul_of_nonneg_right he.1 ha.le]
  apply mul_le_mul_of_nonneg_left _ hh
  have hc := Wall.upper (l := 0) top_ok (by decide) (by decide) (z := centerZ s)
    ⟨hp.le,by norm_num; exact hz.2⟩
  norm_num at hc
  have hq := top_eval hc
  have ha : 0 < 1+3*centerZ s^2+2*centerZ s^3 := by positivity
  apply le_of_mul_le_mul_right _ ha
  unfold c4 hi
  linarith only [hq,high_coord hs,mul_le_mul_of_nonneg_right he.2 ha.le]

theorem profile (hs : s ∈ Ioc 0 Real.pi) :
    center s ∈ Icc (31415/20000*(1-coord s^2)*lo (coord s))
      (31416/20000*(1-coord s^2)*hi (coord s)) := by
  have hx := limits ⟨hs.1.le,hs.2⟩
  have h : 0 ≤ 1-coord s^2 := by linarith only [pow_le_pow_left₀ hx.1 hx.2 2]
  have hl : 0 ≤ lo (coord s) := by unfold lo; positivity
  have hu : 0 ≤ hi (coord s) := by unfold hi; positivity
  have hh := shape hs
  rw [base] at hh
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [Real.pi_gt_d4]) h) hl) hh.1,hh.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d4]) h) hu)⟩

#print axioms shape

end
end VortexM2.Pole
