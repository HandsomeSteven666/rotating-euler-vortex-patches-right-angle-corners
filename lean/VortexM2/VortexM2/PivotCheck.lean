import VortexM2.PivotRow

open Set MeasureTheory Filter
namespace VortexM2.Pivot
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

variable {C D : ℝ → ℝ}

def area (m : ℕ) (F : ℝ → ℝ) (d r p : ℝ) := ∫ s, massTerm m F d r p s ∂phaseMeasure

theorem area_eq (hm : m = 2 ∨ m = 3) (F : ℝ → ℝ) (hd : d ∈ Ioc 0 Real.pi)
    (hr : r ∈ Ioc 0 d) (hp : 0 < p) :
    Clip.area m F d r p = d * area m F d r p := by
  rw [Clip.area,area,← integral_const_mul]
  exact integral_congr_ae ((regular_ae d).mono fun _ hs => (rows hm F hd hr hp hs).1)

theorem score_eq (hm : m = 2 ∨ m = 3) (F : ℝ → ℝ) (hd : d ∈ Ioc 0 Real.pi)
    (hr : r ∈ Ioc 0 d) (hp : 0 < p) (hC : C =ᵐ[phaseMeasure] D) (a : ℝ) :
    Clip.score (Clip.reduced m F d r p) C (d^2*a) =
      d^2 * Clip.score (rowTerm m F d r p) D a := by
  rw [Clip.score,Clip.score,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [regular_ae d,hC] with s hs h
  rw [Clip.diff,Clip.diff,(rows hm F hd hr hp hs).2,h,mul_assoc (d^2),← mul_sub,
    abs_mul,abs_of_nonneg (sq_nonneg d)]

def room (d r p z a : ℝ) :=
  z*(a-4*(p/d)) - ((1-z)+r/d)*(4*(r/d)) - 4*(p/d)^2

theorem room_eq (hd : 0 < d) (r p z a : ℝ) :
    Clip.room d r z (d*a-4*p) - 4*p^2 = d^2*room d r p z a := by
  rw [Clip.room,room]
  field_simp
  ring

structure Check (m : ℕ) (F C : ℝ → ℝ) (d z r p a b : ℝ) : Prop where
  radius : r ∈ Ioc 0 d
  start : p ∈ Ioc 0 Real.pi
  interval : area m F d r p ∈ Icc a b
  left : Clip.score (rowTerm m F d r p) C (a-4*(p/d)) ≤ room d r p z a
  right : Clip.score (rowTerm m F d r p) C (b+4*(r/d)) ≤ room d r p z a

theorem to_bounds (hm : m = 2 ∨ m = 3) (hd : d ∈ Ioc 0 Real.pi)
    (hC : C =ᵐ[phaseMeasure] D) (h : Check m F D d z r p a b) :
    Clip.Bounds m F C d z r p (d*a) (d*b) := by
  have ht := hd.1
  refine ⟨h.radius,h.start,?_,?_,?_⟩
  · rw [area_eq hm F hd h.radius h.start.1]
    exact ⟨mul_le_mul_of_nonneg_left h.interval.1 ht.le,mul_le_mul_of_nonneg_left h.interval.2 ht.le⟩
  · rw [show d*(d*a-4*p)=d^2*(a-4*(p/d)) by field_simp;ring,
      score_eq hm F hd h.radius h.start.1 hC,room_eq ht]
    exact mul_le_mul_of_nonneg_left h.left (sq_nonneg d)
  rw [show d*(d*b+4*r)=d^2*(b+4*(r/d)) by field_simp;ring,
    score_eq hm F hd h.radius h.start.1 hC,room_eq ht]
  exact mul_le_mul_of_nonneg_left h.right (sq_nonneg d)

end
end VortexM2.Pivot
