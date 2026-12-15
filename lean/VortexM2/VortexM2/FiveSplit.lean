import VortexM2.FiveMix

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def SplitAt (d : ℝ) : Prop := ∀ r ∈ Icc d Real.pi,
  (∫ s in d..r, vertical d level s) + (∫ s in r..Real.pi, vertical d roof s) ≤ 0

def Split : Prop := ∀ d ∈ Ioo 0 Real.pi, SplitAt d

theorem arc_int {f : ℝ → ℝ} (hi : Integrable f phaseMeasure) (ha : 0 ≤ a)
    (hb : b ≤ Real.pi) (h : a ≤ b) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr
    (IntegrableOn.mono_set hi (Ioc_subset_Ioc ha hb))

theorem split_of_angular (h : Angular) : Split := by
  intro d hd r hr
  have hp : d ∈ Icc 0 Real.pi := ⟨hd.1.le,hd.2.le⟩
  have i := arc_int (max_int hp) hp.1 hr.2 hr.1
  have j := arc_int (max_int hp) (hp.1.trans hr.1) le_rfl hr.2
  apply le_trans _ (h d hd)
  rw [← intervalIntegral.integral_add_adjacent_intervals i j]
  exact add_le_add
    (intervalIntegral.integral_mono_on hr.1
      (arc_int (vert_int hp inside.1.le) hp.1 hr.2 hr.1) i (fun _ _ => le_max_left _ _))
    (intervalIntegral.integral_mono_on hr.2
      (arc_int (vert_int hp (inside.1.trans inside.2).le) (hp.1.trans hr.1) le_rfl hr.2)
      j (fun _ _ => le_max_right _ _))

theorem tail_bound (hd : d ∈ Ioc 0 Real.pi) (h : Split) (hr : r ∈ Icc d Real.pi) :
    (∫ s in r..Real.pi, gain d s) ≤ -(∫ s, vertical d level s ∂arc d) := by
  rcases hd.2.eq_or_lt with hp|hp
  · have he := le_antisymm hr.2 (hp.symm.trans_le hr.1)
    rw [arc,← intervalIntegral.integral_of_le hd.2,he,hp,
      intervalIntegral.integral_same,intervalIntegral.integral_same,neg_zero]
  have hx : d ∈ Icc 0 Real.pi := ⟨hd.1.le,hd.2⟩
  have i := vert_int hx inside.1.le
  have j := arc_int i (hx.1.trans hr.1) le_rfl hr.2
  have k := arc_int (vert_int hx (inside.1.trans inside.2).le) (hx.1.trans hr.1) le_rfl hr.2
  unfold gain arc
  rw [← intervalIntegral.integral_of_le hd.2,← intervalIntegral.integral_add_adjacent_intervals
    (arc_int i hx.1 hr.2 hr.1) j,intervalIntegral.integral_sub k j]
  linarith only [h d ⟨hd.1,hp⟩ r hr]

end
end VortexM2.Five
