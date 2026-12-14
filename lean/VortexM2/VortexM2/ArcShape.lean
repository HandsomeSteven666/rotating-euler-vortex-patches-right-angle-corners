import VortexM2.ArcTail
import VortexM2.ArcThree
import VortexM2.ArcFour

open Set MeasureTheory Filter
namespace VortexM2.Arc
open Sector Low
noncomputable section
variable {m : ℕ} {d t s y z x u v a b : ℝ} {c : List ℚ} {p : List ℤ}

structure Shape (c : List ℚ) : Prop where
  small : Small c
  range : ∀ z ∈ Icc (0:ℝ) 1, 1-z*centerPolynomial c z ∈ Icc (925/1000) (1131/1000)
  tip : ∀ z ∈ Icc (0:ℝ) (1/3), 9999/10000 ≤ 1-z*centerPolynomial c z
  deriv : ∀ z ∈ Ioo (0:ℝ) 1, monoExpr c z ∈ Icc (779/1000) (1172/1000)

theorem shape (hc : Small (decode p)) (ha : tailTest p = true)
    (hb : geom p = true) (hd : slopeTest p = true) : Shape (decode p) := by
  simp only [geom,slopeTest,Bool.and_eq_true] at hb hd
  refine ⟨hc,?_,?_,?_⟩
  · intro z hz
    have hh : z ∈ Icc (0:ℝ) ((12:ℕ)/((12:ℕ):ℝ)) := by norm_num; exact hz
    have h1 := Wall.lower hb.1.1 (by decide) (by decide) hh
    have h2 := Wall.upper (l := 11309) hb.1.2 (by decide) (by decide) hh
    norm_num at h1 h2
    have he := abs_le.mp (tail_value ha hz)
    exact ⟨by linarith only [he.1,h1],by linarith only [he.2,h2]⟩
  · intro z hz
    have hh : z ∈ Icc (0:ℝ) ((4:ℕ)/((12:ℕ):ℝ)) := by norm_num; exact hz
    have h1 := Wall.lower hb.2 (by decide) (by decide) hh
    norm_num at h1
    have he := abs_le.mp (tail_value (z := z) ha ⟨hz.1,by linarith [hz.2]⟩)
    linarith only [he.1,h1]
  intro z hz
  have hh : z ∈ Icc (0:ℝ) ((12:ℕ)/((12:ℕ):ℝ)) := by norm_num; exact ⟨hz.1.le,hz.2.le⟩
  have h1 := Wall.lower hd.1 (by decide) (by decide) hh
  have h2 := Wall.upper (l := 11460) hd.2 (by decide) (by decide) hh
  norm_num at h1 h2
  have he := abs_le.mp (tail_deriv ha hz)
  exact ⟨by linarith only [he.1,h1],by linarith only [he.2,h2]⟩

theorem shape3 : Shape c3 := shape c3_sum tail3 geom3 slope3
theorem shape4 : Shape c4 := shape c4_sum tail4 geom4 slope4

#print axioms shape3
#print axioms shape4

end
end VortexM2.Arc
