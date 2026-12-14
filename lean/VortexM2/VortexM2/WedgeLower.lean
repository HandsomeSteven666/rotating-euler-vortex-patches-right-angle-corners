import VortexM2.WedgeBalance

open Set MeasureTheory Filter
namespace VortexM2.Wedge
open Vertical Band Source Sector
noncomputable section
variable {m : ℕ} {M d r x y t v a b k R : ℝ} {G : ℝ → ℝ}

def bottom (t y : ℝ) :=
  clip (t/2) (fun z => 250*z) y - clip t (fun _ => 16*t) y

theorem bottom_pos (ht : t ∈ Ioc 0 M) : Integrable (bottom t) (heightMeasure M) ∧
    0 < ∫ y, bottom t y ∂heightMeasure M := by
  have hh : t/2 ∈ Ioc 0 M := ⟨half_pos ht.1,by linarith [ht.1,ht.2]⟩
  obtain ⟨hi,he⟩ := clip_ok ((continuous_const (y := (250:ℝ))).mul continuous_id') hh
  obtain ⟨hj,hf⟩ := clip_ok (continuous_const (y := 16*t)) ht
  refine ⟨hi.sub hj,?_⟩
  unfold bottom
  rw [integral_sub hi hj,he,hf,intervalIntegral.integral_const_mul,integral_id,
    intervalIntegral.integral_const,smul_eq_mul]
  nlinarith [sq_pos_of_pos ht.1]

theorem cut_small (hd : d ∈ Ioc 0 Real.pi) (ht : t ≤ 1) (hy : y ∈ Ioc 0 (t/2))
    (hc : ∀ s ∈ Ioc 0 Real.pi, G s ≤ K*s) (hb : t/2 ≤ G (d/2)) :
    cutHeight G y ≤ d/2 ∧ y ≤ K*cutHeight G y := by
  let S := insert Real.pi {s : ℝ | s ∈ Ioc 0 Real.pi ∧ y ≤ G s}
  have hh : d/2 ∈ S := mem_insert_of_mem _ ⟨⟨half_pos hd.1,by linarith [hd.2,hd.1]⟩,
    hy.2.trans hb⟩
  have hp : 0 < K := by linarith [K1]
  have hl : y/K ∈ lowerBounds S := by
    rintro s (rfl|hs)
    · rw [div_le_iff₀ hp]
      linarith [hy.2,Real.pi_gt_three,mul_le_mul_of_nonneg_right K1 Real.pi_pos.le]
    rw [div_le_iff₀ hp,mul_comm]
    exact hs.2.trans (hc s hs.1)
  refine ⟨csInf_le ⟨_,hl⟩ hh,?_⟩
  rw [mul_comm,← div_le_iff₀ hp]
  exact le_csInf ⟨_,hh⟩ hl

theorem below_net (hm : 9 ≤ m) (hd : d ∈ Ioc 0 Real.pi)
    (ht : t = small*Barrier.curve d) (hg : Monotone G) (hc : ∀ s ∈ Ioc 0 Real.pi, G s ≤ K*s)
    (hb : t/2 ≤ G (d/2)) (h : Cut G d t)
    (hy : y ∈ Ioc 0 (capFor m)) (hne : y ≠ t) : bottom t y ≤ layerNet m G d t y := by
  obtain ⟨ht0,ht1,htd⟩ := small_angle hd ht
  have hr := (layer_cut m hg t y).1
  have hw := wpos m y
  unfold layerNet bottom clip
  rcases lt_or_gt_of_ne hne with hh|hh
  · rw [indicator_of_mem (show y ∈ Ioc 0 t from ⟨hy.1,hh.le⟩)]
    have hl := (front hr hy.1 hh).2
    have hu : weight m y * loss (cutHeight G y) t y ≤ 16*t :=
      (mul_le_mul_of_nonneg_left hl hw.le).trans
      (by linarith only [mul_le_mul_of_nonneg_right (weight_le m hy.1.le) (show 0 ≤ 4*Real.pi*t by positivity),mul_le_mul_of_nonneg_right pi4.le ht0.le])
    rw [net,abs_of_pos (sub_pos.mpr hh),mul_sub]
    rcases le_or_gt y (t/2) with hy'|hy'
    · have hx : y ∈ Ioc 0 (t/2) := ⟨hy.1,hy'⟩
      obtain ⟨h1,h2⟩ := cut_small hd ht1 hx hc hb
      have ha := gain_low hd ⟨hr.1,h1⟩ ht0 ht1 htd hx h2
      rw [indicator_of_mem hx]
      linarith only [hu,mul_le_mul (heavy hm hy.2) ha
        (show 0 ≤ 1000*y by linarith [hy.1]) hw.le]
    rw [indicator_of_not_mem (show y ∉ Ioc 0 (t/2) from fun h => hy'.not_le h.2)]
    exact sub_le_sub (mul_nonneg hw.le (sub_nonneg.mpr
      (maximum hr ⟨hd.1.le,hd.2⟩ (sub_pos.mpr hh)))) hu
  rw [indicator_of_not_mem (show y ∉ Ioc 0 (t/2) from fun h => by linarith [h.2]),
    indicator_of_not_mem (show y ∉ Ioc 0 t from fun h => hh.not_le h.2),sub_zero]
  exact mul_nonneg hw.le (deep_left hr hd ht0 htd hh (above hd h hh))

theorem low (hm : 9 ≤ m) (hd : d ∈ Ioc 0 Real.pi)
    (ht : t = small*Barrier.curve d) (hg : Monotone G) (hc : Cap G (capFor m) K)
    (hb : t/2 ≤ G (d/2)) (h : G d = t) (hf : 0 ≤ flux m G) : 0 < H m G d t := by
  have hm1 : 1 ≤ m := by omega
  have ht0 := (small_angle hd ht).1
  have ht' : t ∈ Ioc 0 (capFor m) := ⟨ht0,h.ge.trans (hc d hd).2.1⟩
  obtain ⟨hi,he⟩ := Wedge.balance hd hg hc m t
  obtain ⟨hj,hj'⟩ := bottom_pos ht'
  have hp := hj'.trans_le (integral_mono_ae hj hi (by
    have hn : ∀ᵐ y ∂heightMeasure (capFor m), y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 (capFor m)) measurableSet_Ioc] with y hy hy'
    apply below_net hm hd ht hg (fun s hs => (hc s hs).2.2) hb _ hy' hy
    rw [← h]; exact at_cut hg d))
  have hn : 0 ≤ t-height m t := by
    rw [height,weight,neg_mul]
    exact (hb_linear_gap_bounds (rate_pos hm1) ht0).1
  rw [he] at hp
  exact (mul_nonneg hn hf).trans_lt (sub_pos.mp (pos_of_mul_pos_right hp (by positivity)))
#print axioms low

end
end VortexM2.Wedge
