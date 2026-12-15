import VortexM2.PolePay

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem fold_mono {f : ℝ → ℝ} (hf : Integrable f phaseMeasure)
    (hh : ∀ x ∈ Ioc 0 1, pay x ≤ f (x*(Real.pi/2)) + f (Real.pi-x*(Real.pi/2))) :
    -(2575/1000) ≤ ∫ s, f s ∂phaseMeasure := by
  have hp := Real.pi_pos
  have hu : 0 < Real.pi/2 := half_pos hp
  have hi : IntervalIntegrable f volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).mpr hf
  have i : IntervalIntegrable f volume 0 (Real.pi/2) := by
    apply hi.mono_set
    rw [uIcc_of_le hu.le,uIcc_of_le hp.le]
    exact Icc_subset_Icc_right (half_le_self hp.le)
  have j : IntervalIntegrable f volume (Real.pi/2) Real.pi := by
    apply hi.mono_set
    rw [uIcc_of_le (half_le_self hp.le),uIcc_of_le hp.le]
    exact Icc_subset_Icc_left hu.le
  have k := (j.comp_sub_left Real.pi).symm
  rw [sub_self,show Real.pi-Real.pi/2=Real.pi/2 by ring] at k
  have hc := (i.add k).comp_mul_right (Real.pi/2)
  rw [zero_div,div_self hu.ne'] at hc
  have he := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one payment.1 hc
    (fun x hx => hh x ⟨hx.1,hx.2.le⟩)
  rw [payment.2,intervalIntegral.integral_comp_mul_right
    (fun s => f s + f (Real.pi-s)) hu.ne',zero_mul,one_mul,smul_eq_mul,
    intervalIntegral.integral_add i k,intervalIntegral.integral_comp_sub_left,
    sub_zero,show Real.pi-Real.pi/2=Real.pi/2 by ring,
    intervalIntegral.integral_add_adjacent_intervals i j,inv_mul_eq_div,le_div_iff₀ hu] at he
  rw [phaseMeasure,← intervalIntegral.integral_of_le hp.le]
  linarith only [he,Real.pi_lt_d4]

theorem angular_floor (hd : d ∈ Ioc 0 Real.pi) :
    -(2575/1000) ≤ ∫ s, density s*turn 0 d s ∂phaseMeasure := by
  have hi := integrable (show Real.pi ∈ Ioc 0 Real.pi from ⟨Real.pi_pos,le_rfl⟩)
  exact (fold_mono hi fun _ hx => pair_pay hx).trans
    (worst hd (antitone.antitoneOn _) hi (integrable hd))

#print axioms angular_floor

end
end VortexM2.Pole
