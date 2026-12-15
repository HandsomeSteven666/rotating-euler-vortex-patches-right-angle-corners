import VortexM2.ClipToll

open Set MeasureTheory Filter
namespace VortexM2.Clip
noncomputable section
variable {d s y t x z a b r u v : ℝ} {F C : ℝ → ℝ} {m i j : ℕ}

def fee (d r s : ℝ) := toll d r s + toll d r (2*Real.pi-s)

theorem toll_part (d r a b : ℝ) : IntervalIntegrable (toll d r) volume a b :=
  (toll_integrable d r).intervalIntegrable

theorem mirror_part (d r : ℝ) : IntervalIntegrable
    (fun s => toll d r (2*Real.pi-s)) volume 0 Real.pi := by
  simpa only [sub_self,show 2*Real.pi-Real.pi=Real.pi by ring] using
    (toll_part d r (2*Real.pi) Real.pi).comp_sub_left (2*Real.pi)

theorem fee_int (d r : ℝ) : Integrable (fee d r) phaseMeasure :=
  ((toll_part d r 0 Real.pi).add (mirror_part d r)).1

theorem fee_mass (hd : d ≤ Real.pi) (hr : r ∈ Ioc 0 d) :
    ∫ s, fee d r s ∂phaseMeasure = 4*r := by
  change ∫ s in Ioc 0 Real.pi, fee d r s = 4*r
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  unfold fee
  rw [intervalIntegral.integral_add (toll_part d r _ _) (mirror_part d r),
    intervalIntegral.integral_comp_sub_left,sub_zero,show 2*Real.pi-Real.pi=Real.pi by ring,
    intervalIntegral.integral_add_adjacent_intervals (toll_part d r _ _) (toll_part d r _ _),
    intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*Real.pi),← toll_mass d r hr.1]
  have he : Ioc (d-r) (d+r) ⊆ Ioc 0 (2*Real.pi) :=
    Ioc_subset_Ioc (sub_nonneg.mpr hr.2) (by linarith only [hd,hr.2])
  unfold toll
  rw [integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr he]

end
end VortexM2.Clip
