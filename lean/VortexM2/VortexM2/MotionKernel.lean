import VortexM2.MotionFactor

open Set MeasureTheory Filter
namespace VortexM2.Motion
open Sector Low
noncomputable section
variable {m : ℕ} {r s d t y u z a b M : ℝ} {G H : ℝ → ℝ} {c : List ℚ} {x : E}

/-- Data at one target d and one regular source s, first at the center
and then at a point of the closed ball. -/
structure At (d s t y : ℝ) : Prop where
  hd : d ∈ Ioc 0 Real.pi
  hs : Regular d s
  ht : t ∈ Icc 0 (2*d)
  hy : 0 < y
  top : t ≤ 16/5
  cap : y ≤ 16/5

structure Move (d s t y u z : ℝ) : Prop extends At d s t y where
  hu : u ∈ Icc 0 (2*d)
  hz : 0 < z
  htiny : |u-t| ≤ radius34*d
  hypos : |z-y| ≤ radius34*s

theorem At.of_graph (hc : Small c) (hx : x ∈ region)
    (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s) :
    At d s (graph c x d) (graph c x s) := by
  have ht := uniform hc hx _ hd
  exact ⟨hd,hs,⟨ht.1,ht.2.2⟩,(profile hc hx).pos _ hs.1.1 hs.1.2,ht.2.1,
    (uniform hc hx _ hs.1).2.1⟩

theorem Move.of_graph (hc : Small c) (hx : x ∈ region)
    (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s) :
    Move d s (graph c 0 d) (graph c 0 s) (graph c x d) (graph c x s) := by
  have h := At.of_graph hc hx hd hs
  exact ⟨At.of_graph hc mem hd hs,h.ht,h.hy,displacement hx hd _,displacement hx hs.1 _⟩

theorem compensation {p q D : ℝ} (hs : s ∈ Ioc 0 Real.pi) (hz : 0 < z)
    (hy : |z-y| ≤ radius34*s) (hp : |p| ≤ D) (hq : |q-p| ≤ radius34*D) :
    s * |2*q*kernelU s z - 2*p*kernelU s y| ≤ 34*radius34*D := by
  rw [show 2*q*kernelU s z - 2*p*kernelU s y =
    2*(q-p)*kernelU s z+2*p*(kernelU s z-kernelU s y) by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hs.1.le).trans
  simp only [abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2)]
  have he := mul_le_mul hq (ub hs hz) (mul_nonneg hs.1.le (abs_nonneg _))
    ((abs_nonneg _).trans hq)
  have hf := mul_le_mul hp (du hs hy) (mul_nonneg hs.1.le (abs_nonneg _))
    ((abs_nonneg _).trans hp)
  linarith only [he,hf]

theorem kernel_diff {p q X Y D : ℝ} (hs : s ∈ Ioc 0 Real.pi) (hz : 0 < z)
    (hy : |z-y| ≤ radius34*s) (hp : |p| ≤ D) (hq : |q-p| ≤ radius34*D) :
    s * |(X - 2*q*kernelU s z) - (Y - 2*p*kernelU s y)| ≤
      s*|X-Y| + 34*radius34*D := by
  rw [show (X - 2*q*kernelU s z) - (Y - 2*p*kernelU s y) =
    X-Y - (2*q*kernelU s z - 2*p*kernelU s y) by ring]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) hs.1.le).trans
  rw [mul_add]
  exact add_le_add le_rfl (compensation hs hz hy hp hq)

theorem near_K (hm : 2 ≤ m) (h : Move d s t y u z) :
    s*|K m d u s z-K m d t s y| ≤
      s*|kernelW d u s z-kernelW d t s y|+68*radius34*d := by
  have hi : |height m u - height m t| ≤ radius34*(2*d) := by
    linarith only [(h_lip hm h.ht.1 h.hu.1).trans h.htiny,mul_pos rp h.hd.1]
  exact (kernel_diff h.hs.1 h.hz h.hypos (h_range hm h.ht) hi).trans_eq (by ring)

theorem far_K (hm : 2 ≤ m) (h : Move d s t y u z) :
    s*|K m d u s z-K m d t s y| ≤
      s*|kernelCorrected d u s z-kernelCorrected d t s y|+68*radius34*d^2 := by
  have hi : |change m u - change m t| ≤ radius34*(2*d^2) := by
    linarith only [gap_lip hm h.ht h.hu h.htiny]
  have e (t y : ℝ) : K m d t s y =
      kernelCorrected d t s y - 2*change m t*kernelU s y := by
    unfold K change kernelCorrected
    ring
  rw [e,e]
  exact (kernel_diff h.hs.1 h.hz h.hypos (gap hm h.ht) hi).trans_eq (by ring)

end
end VortexM2.Motion
