import VortexM2.FourthRow

open Set MeasureTheory Filter
namespace VortexM2.Fourth
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Five (corr decay freq Side)

theorem rectangle (ht : 0 ≤ t) (hr : r ∈ Icc 0 Real.pi) :
    (∫ s in r..Real.pi, col t t s) = 4*(Real.pi-r)*rectPotential (1/2) t +
      2*(correction 0 t 0 0 r - correction 0 t t Real.pi r) := by
  have hi : Integrable (top t)
      (((volume : Measure ℝ).restrict (Ioc r Real.pi)).prod (heightMeasure t)) := by
    have h := w_int 4 t t Arch.full_mem
    unfold heightMeasure
    rw [Measure.prod_restrict]
    unfold rect phaseMeasure heightMeasure at h
    rw [Measure.prod_restrict] at h
    exact IntegrableOn.mono_set h (Set.prod_mono (Ioc_subset_Ioc_left hr.1) (Set.Subset.refl _))
  have hc (x q : ℝ) : IntervalIntegrable (fun y => weight 4 y*corr x r (q-y)) volume 0 t :=
    mass_int ((Five.corr_cont x r).comp (continuous_const.sub continuous_id')) _ _
  have h0 := ((weight_cont 4).mul continuous_id').intervalIntegrable (μ := volume) 0 t
  have hb : (∫ y in (0:ℝ)..t, weight 4 y*y) = rectPotential (1/2) t := by
    rw [intervalIntegral.integral_of_le ht,← show (2:ℝ)/(4:ℕ) = 1/2 by norm_num]
    exact rect_total (by decide : 1 ≤ 4) ht
  have hs : (∫ s in r..Real.pi, col t t s) =
      ∫ y in (0:ℝ)..t, ∫ s in r..Real.pi, top t (s,y) := by
    unfold col
    simp_rw [intervalIntegral.integral_of_le hr.2,intervalIntegral.integral_of_le ht]
    exact integral_integral_swap (f := fun s y => top t (s,y)) hi
  rw [hs,← hb,correction,correction,mass,mass,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub (hc 0 0) (hc Real.pi t),
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h0.const_mul _)
      (((hc 0 0).sub (hc Real.pi t)).const_mul _),
    intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  apply integral_congr_ae
  have hn : ∀ᵐ y ∂heightMeasure t, y ≠ t := ae_restrict_of_ae (by rw [ae_iff];simp)
  filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 t)
    measurableSet_Ioc] with y hy hy'
  exact row r ⟨hy'.1,lt_of_le_of_ne hy'.2 hy⟩

end
end VortexM2.Fourth
