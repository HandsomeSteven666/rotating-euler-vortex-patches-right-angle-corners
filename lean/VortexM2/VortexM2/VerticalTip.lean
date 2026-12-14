import VortexM2.VerticalIdentity
import VortexM2.TopPotential

open Set MeasureTheory Filter
namespace VortexM2.Vertical
open Source Band Sector
noncomputable section
variable {m : ℕ} {M κ d s r t y x : ℝ} {G : ℝ → ℝ}

theorem tip_bound (hm : 1 ≤ m) (hd : d ∈ Ioc 0 Real.pi) (h : Cut G d t)
    (hd' : d ≤ Real.pi/2) (ht : t ∈ Ioc 0 M) (hg : Monotone G) :
    2*Real.pi*rectPotential (2/m) t ≤ t * block M G (signal m d t (1/t)) := by
  let A := (Ioc 0 t).indicator (fun y => weight m y*y)
  have he := inter_eq_left.mpr (Ioc_subset_Ioc_right (a := (0:ℝ)) ht.2)
  have ha : Integrable A (heightMeasure M) := by
    rw [show A = (Ioc 0 t).indicator (fun y => weight m y*y) from rfl, integrable_indicator_iff measurableSet_Ioc,IntegrableOn,
      heightMeasure,Measure.restrict_restrict measurableSet_Ioc,he]
    exact (((weight_cont m).mul continuous_id').intervalIntegrable 0 t).1
  have hb : (∫ y, A y ∂heightMeasure M) = rectPotential (2/m) t := by
    unfold A
    rw [integral_indicator measurableSet_Ioc, heightMeasure,
      Measure.restrict_restrict measurableSet_Ioc,he]
    exact rect_total hm ht.1.le
  obtain ⟨hi,hi'⟩ := horizontal hg (signal_int m M t (1/t) ⟨hd.1.le,hd.2⟩)
  rw [hi',← hb,← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae (ha.const_mul _) (hi.const_mul _)
  have hn : ∀ᵐ y ∂heightMeasure M, y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 M)
    measurableSet_Ioc] with y hy hy'
  have h0 := ht.1
  have hu := signed hd h hd' (layer_cut m hg t y).1 h0 hy'.1 hy.symm
  have hw : 0 < weight m y := Real.exp_pos _
  rw [horiz,signal_section m _ _ _ hy.symm hy'.1]
  refine le_trans ?_ (le_of_eq (show weight m y * (F (cutHeight G y) 0 y -
    F (cutHeight G y) d (t-y) + t*J (cutHeight G y) d (t-y)) = _ by field_simp; ring_nf; simp))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hw.le)
  unfold A
  by_cases hc : y ≤ t
  · rw [if_pos hc,indicator_of_mem (show y ∈ Ioc 0 t from ⟨hy'.1,hc⟩)]
    exact le_of_eq (by ring)
  rw [if_neg hc,indicator_of_not_mem (show y ∉ Ioc 0 t from fun h => hc h.2)]
  simp

theorem rate_pos (hm : 1 ≤ m) : 0 < 2/(m:ℝ) := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  positivity

theorem rect_id (hm : 1 ≤ m) (t : ℝ) :
    height m t - t*weight m t = (2/m) * rectPotential (2/m) t := by
  have hb := rate_pos hm
  unfold height rectPotential weight
  generalize 2/(m:ℝ) = b at *
  field_simp
  ring

theorem rect_pos (hm : 1 ≤ m) (ht : 0 < t) : 0 < rectPotential (2/m) t := by
  have hb := rate_pos hm
  have he := Real.add_one_lt_exp (mul_pos hb ht).ne'
  unfold rectPotential
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
  exact div_pos (sub_pos.mpr ((div_lt_one (Real.exp_pos _)).mpr (by linarith))) (by positivity)

theorem tip (hm : 1 ≤ m) (hd : d ∈ Ioc 0 Real.pi) (h : Cut G d t)
    (hd' : d ≤ Real.pi/2) (ht : t ∈ Ioc 0 M) (hg : Monotone G) (hc : Cap G M κ)
    (hs : 1/4 < speed m G) (hz : H m G d t = 0) : 0 < boundary m G d t := by
  have hi := tip_bound hm hd h hd' ht hg
  have hu := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1/(4*Real.pi))
  rw [mul_left_comm (1/(4*Real.pi)) t,at_root hm ⟨hd.1.le,hd.2⟩ ht.1 hg.measurable hc hz,
    show 1/(4*Real.pi)*(2*Real.pi*rectPotential (2/m) t) =
      (1:ℝ)/2*rectPotential (2/m) t by field_simp; ring,
    mul_add,← mul_assoc t _ (flux m G),show t*(1/t*height m t-weight m t) =
      height m t-t*weight m t by have := ht.1; field_simp,rect_id hm] at hu
  have hf : (2/(m:ℝ))*flux m G < 1/2 := by
    unfold speed at hs
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith
  have hq := mul_lt_mul_of_pos_right hf (rect_pos hm ht.1)
  apply pos_of_mul_pos_right _ ht.1.le
  linarith only [hu,hq]

#print axioms tip

end
end VortexM2.Vertical
