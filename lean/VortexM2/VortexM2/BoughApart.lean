import VortexM2.BoughChord

open Set MeasureTheory Filter
namespace VortexM2.Bough
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Canopy (axis axis_size one Site)
open BoundaryLog (pad)

theorem separated (hl : ‖X‖ ≤ 128) (hr : ‖Y‖ ≤ 128)
    (he : X-Y = -T-axis p) (hp : pad 1 ≤ |p|)
    (ha : |r| ≤ |p|) (hb : ‖T-(r:ℂ)‖ ≤ |p|/2) : Apart X Y := by
  have hi := (Complex.abs_im_le_norm _).trans hb
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
  have hh := norm_sub_le_norm_sub_add_norm_sub T (r:ℂ) 0
  rw [sub_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs] at hh
  have hd : |p|/2 ≤ |(X-Y).im| := by
    rw [he,Complex.sub_im,Complex.neg_im,axis,Complex.mul_I_im,Complex.ofReal_re,abs_sub_comm]
    have ht := abs_sub_abs_le_abs_sub p (-T.im)
    rw [abs_neg] at ht
    linarith only [ht,hi]
  refine ⟨hl,hr,?_,?_⟩
  · unfold pad at hp
    linarith only [hp,hd]
  have hn : ‖X-Y‖ ≤ ‖T‖ + |p| := by
    rw [he]
    simpa only [norm_neg,axis_size] using norm_sub_le (-T) (axis p)
  linarith only [hd,hn,hh,ha,hb,abs_nonneg p]

theorem left_bound (ht : audit A = true) (hx : Site x) (hz : 14 ≤ Z.re) :
    ‖-lift A x Z‖ ≤ 128 := by
  rw [norm_neg]
  linarith only [size ht hx.range hz,hx.range.2]

theorem base_apart (ht : audit A = true) (hx : Site x) (hz : 14 ≤ Z.re) :
    Apart (-lift A x Z) (axis x) := by
  refine separated (T:=lift A x Z) (p:=x) (r:=x) (left_bound ht hx hz) ?_ rfl
    (hx.start.trans (le_abs_self _)) le_rfl ?_
  · rw [axis_size,abs_of_pos hx.range.1]
    exact hx.range.2.trans (by norm_num)
  · rw [abs_of_pos hx.range.1]
    linarith only [level ht hx.range hz,hx.range.1]

theorem side_apart (ht : audit A = true) (hx : Site x) (hz : 14 ≤ Z.re)
    (ha : |x-1| ≤ |p|) (hb : |p| ≤ 97) :
    Apart (-lift A x Z) (axis p-lift A 1 Z) := by
  refine separated (T:=lift A x Z-lift A 1 Z) (r:=x-1) (left_bound ht hx hz)
    ?_ (by ring) (hx.diff.trans ha) ha ((drift ht hx.range hz).trans (by linarith only [ha]))
  refine (norm_sub_le _ _).trans ?_
  rw [axis_size]
  linarith only [hb,size ht one hz]

end
end VortexM2.Bough
