import VortexM2.EdgeMass

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

def largeT (d t : ℝ) := t ∈ Icc (119/100*d) (63/50*d)
def first (d v : ℝ) := major d v - 474/100*v
def second (d v : ℝ) := major d v - 29/50*d

theorem bounds (hd : d ∈ Zone) (ht : largeT d t) :
    0 < t ∧ d ≤ t ∧ t+d ≤ endY ∧ t+d ≤ 8/5 := by
  unfold endY
  have h1 := ht.1
  have h2 := ht.2
  have hp := hd.1
  have hu := hd.2
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem peak (hd : d ∈ Zone) (hr : r ∈ Icc 0 Real.pi) (hy : 0 < y) (hv : 0 < v) :
    weight m y * gainA r v d ≤ major d v := by
  have h : 0 ≤ gainA r v d :=
    sub_nonneg.mpr (maximum hr ⟨hd.1.le,(small_phase hd).2⟩ hv)
  exact (mul_le_of_le_one_left h (weight_le m hy.le)).trans (rough hr (small_phase hd) hv)

theorem before (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Zone)
    (ht : largeT d t) (hy : 0 < y) (h : y < t) :
    layerNet m G d t y ≤ first d (t-y) := by
  have hr := (layer_cut m hg.2 t y).1
  have hy' : y ∈ Ioc 0 endY := ⟨hy,by linarith [hd.1,(bounds hd ht).2.2.1]⟩
  have hl := mul_le_mul_of_nonneg_left (front hr hy h).1 (wpos m y).le
  have hu := peak (m := m) hd hr hy (sub_pos.mpr h)
  rw [layerNet,net,abs_of_pos (sub_pos.mpr h),first]
  linarith only [hl,hu,mul_le_mul_of_nonneg_left (mass_min hm hg hy') (sub_nonneg.mpr h.le)]

theorem between (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Zone)
    (ht : largeT d t) (h : t < y) (he : y ≤ t+d) :
    layerNet m G d t y ≤ second d (y-t) := by
  have hr := (layer_cut m hg.2 t y).1
  have hp := hd.1
  have ht' := bounds hd ht
  have hy := ht'.1.trans h
  have hl := mul_le_mul_of_nonneg_left (debit_min hr ht'.1 h) (wpos m y).le
  have hu := peak (m := m) hd hr hy (sub_pos.mpr h)
  have hx : 29/50*d ≤ 94/100*y⁻¹*t^2 := by
    rw [← div_eq_mul_inv,div_mul_eq_mul_div (94/100) y,le_div_iff₀ hy]
    linarith only [pow_le_pow_left₀ (by positivity) ht.1 2,
      mul_le_mul_of_nonneg_left (show y ≤ 226/100*d by linarith [ht.2]) hp.le,sq_nonneg d]
  rw [layerNet,net,abs_of_neg (sub_neg.mpr h),neg_sub,second]
  linarith only [hl,hu,hx,mul_le_mul_of_nonneg_right
    (price hm hg ⟨hy,he.trans ht'.2.2.1⟩) (sq_nonneg t)]

end
end VortexM2.Edge
