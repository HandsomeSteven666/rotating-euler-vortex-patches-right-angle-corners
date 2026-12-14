import VortexM2.EdgeExtension

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

def smallT (d t : ℝ) := t ∈ Icc (37/50*d) (4/5*d)
def start (d : ℝ) := 21/20*d

theorem pt (hd : d ∈ Zone) (ht : smallT d t) : t ∈ Ioc 0 d :=
  ⟨by linarith [ht.1,hd.1],by linarith [ht.2,hd.1]⟩

theorem extra (hd : d ∈ Zone) (ht : smallT d t) (hy : start d ≤ y)
    (hr : r ∈ Icc 0 Real.pi) :
    (1-d^2)*(d^2-t^2)*curvature r y ≤ gainA r (y-t) d - gainA r (y-t) t := by
  unfold start at hy
  have hp := hd.1
  have ht' := pt hd ht
  have hv : 0 < y-t := by linarith [ht'.2]
  let f (x : ℝ) := (1-d^2)*x^2*curvature r y
  have h : f d - f t ≤ gainA r (y-t) d - gainA r (y-t) t := by
    apply low_gain r hv ht'.2
    intro x hx
    have hx' := ht'.1.le.trans hx.1
    have he : Real.cosh (y-t)+x^2/2 ≤ Real.cosh y := by
      have hh : d^2 ≤ 2*y*t-t^2 := by
        linarith only [sq_nonneg d,
          mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2),
          mul_le_mul_of_nonneg_left ht.1 hp.le,mul_le_mul_of_nonneg_left hy ht'.1.le]
      have h1 := add_cosh hv ht'.1.le
      rw [sub_add_cancel] at h1
      linarith only [h1,hh,pow_le_pow_left₀ hx' hx.2 2]
    refine ⟨_,rise hr hd hv ⟨hx',hx.2⟩ (by linarith) he,?_⟩
    convert (((hasDerivAt_pow 2 x).const_mul (1-d^2)).mul_const (curvature r y)) using 1
    norm_num
    ring
  unfold f at h
  linarith only [h]

theorem more (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Zone)
    (ht : smallT d t) (hy : y ∈ Ioc (start d) endY) :
    169/500*d^2*y⁻¹ ≤ weight m y*(gainA (cutHeight G y) (y-t) d -
      gainA (cutHeight G y) (y-t) t) := by
  have hp : 0 < y := by have h := hy.1; unfold start at h; linarith [hd.1]
  have h1 : 999/1000 ≤ 1-d^2 := by nlinarith [hd.1,hd.2]
  have h2 : 9/25*d^2 ≤ d^2-t^2 := by
    linarith only [pow_le_pow_left₀ (pt hd ht).1.le ht.2 2]
  have h3 := price hm hg (y := y) ⟨hp,hy.2⟩
  have h4 := mul_le_mul h1 h2 (by positivity) (by linarith)
  have h5 := mul_le_mul h4 h3 (by positivity) (le_trans (by positivity) h4)
  linarith only [h5,mul_le_mul_of_nonneg_left
    (extra hd ht hy.1.le (layer_cut m hg.2 t y).1) (wpos m y).le,
    mul_nonneg (sq_nonneg d) (inv_pos.mpr hp).le]

theorem extra_wide (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Zone)
    (ht : smallT d t) (hy : y ∈ Ioc endY (1/5)) :
    6/25*d^2*y⁻¹ ≤ weight m y*(gainA (cutHeight G y) (y-t) d -
      gainA (cutHeight G y) (y-t) t) := by
  have hp : 0 < y := by have h := hy.1; unfold endY at h; linarith
  have h1 : 999/1000 ≤ 1-d^2 := by nlinarith [hd.1,hd.2]
  have h2 : 9/25*d^2 ≤ d^2-t^2 := by
    linarith only [pow_le_pow_left₀ (pt hd ht).1.le ht.2 2]
  have h3 := wide_price hm hg (y := y) ⟨hp,hy.2⟩
  have h4 := mul_le_mul h1 h2 (by positivity) (by linarith)
  have h5 := mul_le_mul h4 h3 (by positivity) (le_trans (by positivity) h4)
  linarith only [h5,mul_le_mul_of_nonneg_left
    (extra (y := y) hd ht (by have h := hy.1; unfold start; unfold endY at h; linarith [hd.2]) (layer_cut m hg.2 t y).1) (wpos m y).le,
    mul_nonneg (sq_nonneg d) (inv_pos.mpr hp).le]

end
end VortexM2.Edge
