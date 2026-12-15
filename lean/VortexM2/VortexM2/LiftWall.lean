import VortexM2.LiftCut

open Set MeasureTheory Filter
namespace VortexM2.Lift
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Arch Wedge Vertical

theorem high_cut (hm : 1 ≤ m) (hm6 : M ≤ 6) (hbM : 2/(m:ℝ)*M ≤ 6/5) (hd : d ∈ Ioc 0 Real.pi) (hd' : 1000000*d ≤ t)
    (ht : t ∈ Ioc 0 M) (hg : Monotone G) (hc : Cap G M k)
    (hz : Cut G d t) (hf : flux m G ≤ height m M) : H m G d t < 0 := by
  have hm' : 1 ≤ m := by omega
  have hu : Cap G 12 k := fun s hs => ⟨(hc s hs).1,
    (hc s hs).2.1.trans (by linarith),(hc s hs).2.2⟩
  obtain ⟨hi,he⟩ := Wedge.balance hd hg hu m t
  obtain ⟨hj,hj'⟩ := integrated m (show t ∈ Ioc 0 6 from ⟨ht.1,ht.2.trans hm6⟩)
  have hh := le_trans (integral_mono_ae hi hj (by
    have hn : ∀ᵐ y ∂heightMeasure 12, y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 12) measurableSet_Ioc] with y hy hy'
    exact Wedge.top_bound m hd hd' (ht.2.trans hm6) hg hz hy' hy)) hj'
  rw [he,← total_id hm' ht.1] at hh
  have hh' : (2/m)*flux m G ≤ 3/4 := by
    have hb := Vertical.rate_pos hm'
    have hf' := mul_le_mul_of_nonneg_left hf hb.le
    rw [height,mul_div_cancel₀ _ hb.ne'] at hf'
    linarith only [hf',mass_floor hm hbM (le_refl M)]
  have hv := budget hm hbM ht
  have hp := sq_pos_of_pos ht.1
  have hx : 0 < total m t := by linarith
  have h1 := mul_le_mul_of_nonneg_right hh' (mul_pos Real.pi_pos hx).le
  have h2 := mul_lt_mul_of_pos_right Real.pi_gt_three hx
  apply neg_of_mul_neg_right _ (show 0 ≤ 4*Real.pi by positivity)
  linarith only [hh,hv,hp,h1,h2]

theorem wall_cont (M : ℝ) : ContinuousOn (hi M) (Icc 0 Real.pi) := by
  refine ContinuousOn.congr (f := fun d => min (big*Barrier.curve d) M) ?_ ?_
  · unfold Barrier.curve
    fun_prop
  intro d hd
  rw [hi,Barrier.upper,Barrier.eval _ hd]

theorem probes {ts : List ℝ} (hm : 1 ≤ m) (hM : M ∈ Icc 1 6)
    (hbM : 2/(m:ℝ)*M ≤ 6/5) (hg : G ∈ strip lo (hi M))
    (hf : raiseAt m M lo (hi M) ts G = G)
    (ht : t ∈ ts) (hx : t ∈ Ioo 0 M) : H m G (cutHeight G t) t ≤ 0 := by
  have e := Arch.cone hM
  apply test_cut e hg hf (wall_cont M) ht hx.1
  intro d hd hc hu
  rw [hi,Barrier.upper,Barrier.eval _ ⟨hd.1.le,hd.2⟩] at hu
  have ha : 1000000*d ≤ t := by
    apply le_trans _ ((min_le_iff.mp hu).resolve_right hx.2.not_le)
    unfold big
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (Barrier.base ⟨hd.1.le,hd.2⟩).1
    nlinarith [Real.pi_gt_three,hd.1]
  have hm' : 1 ≤ m := by omega
  have hb := flux_bounds hm' hg.2.measurable
    (fun _ h h' => (interior_height e hg ⟨h,h'⟩).1)
    (fun s h => (e.cap hg s h).2.1)
  exact (high_cut hm hM.2 hbM hd ha ⟨hx.1,hx.2.le⟩ hg.2 (e.cap hg) hc hb.2).le

end
end VortexM2.Lift
