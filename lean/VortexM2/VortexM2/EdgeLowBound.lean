import VortexM2.EdgeLowPoint

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

def fee (t y : ℝ) := clip t (fun _ => 63/10*t) y + clip (t/2) (fun z => 63/10*(t-2*z)) y
def bonus (d y : ℝ) := (Ioc (start d) endY).indicator (fun z => 169/500*d^2*z⁻¹) y +
  (Ioc endY (1/5)).indicator (fun z => 6/25*d^2*z⁻¹) y
def lower (d t y : ℝ) := bonus d y - fee t y - 7*d^3

theorem early (hd : d ∈ Zone) (hr : r ∈ Icc 0 Real.pi)
    (hy : 0 < y) (hh : y < t) :
    -fee t y ≤ weight m y*net r d t y := by
  have ht := hy.trans hh
  have hv := sub_pos.mpr hh
  have he : loss r t y ≤ fee t y ∧ 0 ≤ fee t y := by
    have hu : t*J r 0 y ≤ 63/10*t := by
      linarith only [mul_le_mul_of_nonneg_left (jbound hr 0 hy).2 ht.le,
        mul_le_mul_of_nonneg_left Real.pi_lt_d2.le ht.le]
    unfold fee clip loss
    rw [indicator_of_mem (show y ∈ Ioc 0 t from ⟨hy,hh.le⟩),abs_of_pos hv]
    rcases le_or_gt y (t/2) with h|h
    · rw [indicator_of_mem (show y ∈ Ioc 0 (t/2) from ⟨hy,h⟩)]
      have hh' : y ≤ t-y := by linarith
      have hJ : J r 0 (t-y) ≤ 63/10 := by linarith [(jbound hr 0 hv).2,Real.pi_lt_d2]
      exact ⟨by linarith only [hu,(change hr hy hh').2,
        mul_le_mul_of_nonneg_right hJ (sub_nonneg.mpr hh')],by linarith⟩
    rw [indicator_of_not_mem (show y ∉ Ioc 0 (t/2) from fun e => h.not_le e.2),add_zero]
    have hh' : t-y ≤ y := by linarith
    exact ⟨by linarith only [hu,(change hr hv hh').1,
      mul_nonneg (jbound hr 0 hv).1 (sub_nonneg.mpr hh')],by positivity⟩
  have hg : 0 ≤ gainA r (t-y) d :=
    sub_nonneg.mpr (maximum hr ⟨hd.1.le,(small_phase hd).2⟩ hv)
  rw [net,abs_of_pos hv]
  linarith only [mul_le_mul_of_nonneg_right (weight_le m hy.le) he.2,
    mul_le_mul_of_nonneg_left he.1 (wpos m y).le,mul_nonneg (wpos m y).le hg]

theorem bound (hm : 5 ≤ m) (hg : G ∈ Cell.band m) (hd : d ∈ Zone)
    (ht : smallT d t) (hy : 0 < y) (hne : y ≠ t) :
    lower d t y ≤ layerNet m G d t y := by
  have hr := (layer_cut m hg.2 t y).1
  have ht' := pt hd ht
  have hp := hd.1
  unfold lower layerNet
  rcases lt_or_gt_of_ne hne with h|h
  · rw [bonus,indicator_of_not_mem (show y ∉ Ioc (start d) endY from fun he => by
      have hx := he.1; unfold start at hx; linarith [ht'.2])]
    rw [indicator_of_not_mem (show y ∉ Ioc endY (1/5) from fun he => by
      have hx := he.1; unfold endY at hx; linarith [ht'.2,hd.2])]
    linarith only [early (m := m) hd hr hy h,pow_nonneg hp.le 3]
  have hf : fee t y = 0 := by
    unfold fee clip
    rw [indicator_of_not_mem (show y ∉ Ioc 0 t from fun e => h.not_le e.2),
      indicator_of_not_mem (show y ∉ Ioc 0 (t/2) from fun e => by linarith [e.2]),zero_add]
  have hx : bonus d y ≤ weight m y*(gainA (cutHeight G y) (y-t) d -
      gainA (cutHeight G y) (y-t) t) := by
    by_cases he : y ∈ Ioc (start d) endY
    · rw [bonus,indicator_of_mem he,indicator_of_not_mem (show y ∉ Ioc endY (1/5) from
        fun hf => hf.1.not_le he.2),add_zero]
      exact more hm hg hd ht he
    rw [bonus,indicator_of_not_mem he,zero_add]
    by_cases hf : y ∈ Ioc endY (1/5)
    · rw [indicator_of_mem hf]; exact extra_wide hm hg hd ht hf
    rw [indicator_of_not_mem hf]
    exact mul_nonneg (wpos m y).le (sub_nonneg.mpr (gain_mono hr (sub_pos.mpr h)
      ⟨ht'.1.le,ht'.2.trans (small_phase hd).2⟩ ⟨hp.le,(small_phase hd).2⟩ ht'.2))
  rw [hf,net,abs_of_neg (sub_neg.mpr h),neg_sub]
  linarith only [hx,mul_le_mul_of_nonneg_left (base hr hd ht' h) (wpos m y).le,
    mul_le_mul_of_nonneg_right (weight_le m hy.le) (pow_nonneg hp.le 3)]

end
end VortexM2.Edge
