import VortexM2.FiveSplit

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def depth (G : ℝ → ℝ) (s : ℝ) := height 5 (G s) - height 5 level

def secant (G : ℝ → ℝ) (d s : ℝ) :=
  (shift * vertical d level s + depth G s * gain d s)/shift

theorem shift_pos : 0 < shift := (by norm_num : (0:ℝ) < 81/100).trans_le shift_low

theorem secant_int (hd : d ∈ Ioc 0 Real.pi) (hg : G ∈ profiles) (hq : G d = level) (h : Split) :
    Integrable (secant G d) (arc d) ∧ (∫ s, secant G d s ∂arc d) ≤ 0 := by
  have hp : d ∈ Icc 0 Real.pi := ⟨hd.1.le,hd.2⟩
  have hi : Integrable (vertical d level) (arc d) :=
    IntegrableOn.mono_set (vert_int hp inside.1.le) (Ioc_subset_Ioc_left hp.1)
  have hj : Integrable (gain d) (arc d) :=
    (show Integrable (vertical d roof) (arc d) from
      IntegrableOn.mono_set (vert_int hp (inside.1.trans inside.2).le)
        (Ioc_subset_Ioc_left hp.1)).sub hi
  have hm : Monotone (depth G) :=
    fun _ _ hab => sub_le_sub_right (hmono (hg.2 hab)) _
  have hc : ∀ s ∈ Ioc d Real.pi, depth G s ∈ Icc 0 shift := by
    intro s hs
    have he := cone.cap hg s ⟨hd.1.trans hs.1,hs.2⟩
    exact ⟨sub_nonneg.mpr (hmono (hq.symm.trans_le (hg.2 hs.1.le))),
      sub_le_sub_right (hmono he.2.1) _⟩
  obtain ⟨i,he⟩ := mixing hd.2 shift_pos.le hm hc hj
    (fun _ hr => tail_bound hd h hr)
  refine ⟨((hi.const_mul shift).add i).div_const shift,?_⟩
  unfold secant
  rw [integral_div,integral_add (hi.const_mul shift) i,integral_const_mul]
  apply div_nonpos_of_nonpos_of_nonneg _ shift_pos.le
  linarith only [he]

theorem cut_int (hd : d ∈ Ioc 0 Real.pi) (hg : G ∈ profiles) (hq : G d = level) (h : Split) :
    Integrable ((Ioc d Real.pi).indicator (secant G d)) phaseMeasure ∧
      (∫ s, (Ioc d Real.pi).indicator (secant G d) s ∂phaseMeasure) ≤ 0 := by
  obtain ⟨hi,he⟩ := secant_int hd hg hq h
  have hs := inter_eq_left.mpr (Ioc_subset_Ioc_left (b := Real.pi) hd.1.le)
  unfold phaseMeasure
  rw [integrable_indicator_iff measurableSet_Ioc,IntegrableOn,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,hs]
  exact ⟨hi,he⟩

end
end VortexM2.Five
