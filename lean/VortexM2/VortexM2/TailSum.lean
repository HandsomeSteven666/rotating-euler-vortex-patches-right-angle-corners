import VortexM2.TailMoments

open Set MeasureTheory Filter
namespace VortexM2.Tail
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

variable {G : ℝ → ℝ} {Y : ℝ}

def near (m : ℕ) (G : ℝ → ℝ) (d r : ℝ) :=
  ∫ s in (0:ℝ)..r, Pivot.vertical m d (G d) s (G s)

theorem crop (hm : m = 2 ∨ m = 3) (hd : d ∈ Ioc 0 Real.pi)
    (hr : r ∈ Ioc 0 Real.pi) (G : ℝ → ℝ) :
    (∫ s in (0:ℝ)..r, Sector.inner m d s (G s) (G d)) = d^2 * near m G d r := by
  rw [near,intervalIntegral.integral_of_le hr.1.le,intervalIntegral.integral_of_le hr.1.le,
    ← integral_const_mul]
  apply integral_congr_ae
  have he : ∀ᵐ s ∂volume.restrict (Ioc 0 r), Regular d s :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hr.2) le_rfl) (regular_ae d)
  exact he.mono fun _ hs => Pivot.vertical_eq hm hd hs _ _

theorem integral_error (hm : m = 2 ∨ m = 3) (hd : d ∈ Ioc 0 Real.pi)
    (hG : Measurable G) (hc : Cap G Y 5) (hr : r ∈ Ioc 0 Real.pi) (hx : 64*d ≤ r)
    (hi : IntervalIntegrable (fun s => Sector.inner m d s (G s) (G d)) volume r Real.pi) :
    |(∫ s in r..Real.pi, Sector.inner m d s (G s) (G d)) - d^2 * tail m G d (G d) r| ≤
    450000*d^3*r⁻¹ := by
  obtain ⟨hj,he⟩ := column_i m hG hc hr d (G d)
  rw [← he,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub hi (hj.const_mul _)]
  have ha := hd.1
  have hv := hi.sub (hj.const_mul (d^2))
  obtain ⟨_,ik,hk⟩ := Tip.powers hr.1 Real.pi_pos
  have hp := ik.const_mul (450000*d^3)
  refine (intervalIntegral.abs_integral_le_integral_abs hr.2).trans
    ((intervalIntegral.integral_mono_on hr.2 hv.abs hp ?_).trans ?_)
  · intro s hs
    have hs' : s ∈ Ioc 0 Real.pi := ⟨hr.1.trans_le hs.1,hs.2⟩
    have hz : Regular d s := ⟨hs',by linarith only [ha,hs.1,hx],
      by linarith only [ha,hx,hr.2,hs.2]⟩
    exact column_error hm hd ⟨(hc d hd).1,(hc d hd).2.2⟩ hz (hx.trans hs.1)
      ⟨(hc s hs').1,(hc s hs').2.2⟩
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

theorem compression (hm : m = 2 ∨ m = 3) (hd : d ∈ Ioc 0 Real.pi)
    (hG : Measurable G) (hc : Cap G Y 5) (hr : r ∈ Ioc 0 Real.pi) (hx : 64*d ≤ r) :
    |Pivot.total m G d - (near m G d r + tail m G d (G d) r)| ≤ 450000*(d/r) := by
  let J := fun s => Sector.inner m d s (G s) (G d)
  have hi : IntegrableOn J (Ioc (0:ℝ) Real.pi) volume :=
    inner_int (by omega : 1 ≤ m) (Ioc_subset_Icc_self hd) (hc d hd).1 hG hc
  have ha : IntervalIntegrable J volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le]
    exact hi.mono_set (Ioc_subset_Ioc_right hr.2)
  have hb : IntervalIntegrable J volume r Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2]
    exact hi.mono_set (Ioc_subset_Ioc_left hr.1.le)
  have he : (∫ s in (0:ℝ)..Real.pi, J s) = d^2*Pivot.total m G d := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,Pivot.total,← integral_const_mul]
    exact integral_congr_ae ((regular_ae d).mono fun _ hs => Pivot.vertical_eq hm hd hs _ _)
  have e := intervalIntegral.integral_add_adjacent_intervals ha hb
  rw [he,show (∫ s in (0:ℝ)..r, J s) = _ from crop hm hd hr G] at e
  have hp := hd.1
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [← abs_of_pos (pow_pos hp 2),← abs_mul,abs_of_pos (pow_pos hp 2)]
  have ht : d^2*(Pivot.total m G d - (near m G d r + tail m G d (G d) r)) =
      (∫ s in r..Real.pi, J s) - d^2*tail m G d (G d) r := by
    linarith only [e]
  rw [ht]
  exact (integral_error hm hd hG hc hr hx hb).trans_eq (by ring)

end
end VortexM2.Tail
