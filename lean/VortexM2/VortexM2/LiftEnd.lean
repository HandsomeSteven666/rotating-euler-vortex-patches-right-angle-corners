import VortexM2.LiftTrial

open Set MeasureTheory Filter
namespace VortexM2.Lift
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Topology

/-- At the last angle the level from a test can be higher than the whole
    graph. The vertical estimate on the far half still applies there. -/
theorem end_neg (hm : 1 ≤ m) (e : Cone L U M κ) (hg : G ∈ strip L U)
    (ht : G Real.pi < t) (hneg : H m G Real.pi (G Real.pi) < 0) :
    H m G Real.pi t < 0 := by
  let f := H m G Real.pi
  let a := G Real.pi
  have hp : 0 < a := (interior_height e hg ⟨Real.pi_pos,le_rfl⟩).1
  have hd : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le,le_rfl⟩
  have hc : ContinuousOn f (Icc a t) := fun y hy =>
    (height_deriv hm hd (hp.trans_le hy.1) hg.2.measurable (e.cap hg)).continuousAt.continuousWithinAt
  by_contra! htop
  let R := {u | u ∈ Icc a t ∧ f u = 0}
  have hR : IsCompact R := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hc (continuousOn_const (c := (0:ℝ)))) (fun _ h => h.1)
  have hn : R.Nonempty := intermediate_value_Icc ht.le hc ⟨hneg.le,htop⟩
  obtain ⟨r,hr⟩ := hR.exists_isLeast hn
  have hz : f r = 0 := hr.1.2
  have ha : a < r := lt_of_le_of_ne hr.1.1.1 (fun h => hneg.ne
    (show f a = 0 from (congrArg f h).trans hz))
  have hh : Cut G Real.pi r :=
    ⟨fun _ _ h => (hg.2 h.le).trans ha.le, fun _ hx h => (h.not_le hx.2).elim⟩
  have hv := Vertical.far_half hm ⟨Real.pi_pos,le_rfl⟩ hh (half_le_self Real.pi_pos.le)
    (hp.trans ha) hg.2 (e.cap hg) (fun _ hx => (interior_height e hg hx).1) hz
  have hder := height_deriv hm hd (hp.trans ha) hg.2.measurable (e.cap hg)
  change H m G Real.pi r = 0 at hz
  rw [hz,mul_zero,sub_zero] at hder
  have hq : ∀ᶠ x in 𝓝[<] r, x ∈ Ioo a r := Ioo_mem_nhdsLT ha
  have hd' := (hasDerivAt_iff_tendsto_slope.mp hder).eventually_lt_const (neg_neg_of_pos hv)
  obtain ⟨x,hx,h⟩ := (hq.and (hd'.filter_mono (nhdsLT_le_nhdsNE _))).exists
  rw [slope_def_field,hz,sub_zero,div_neg_iff] at h
  have hu : 0 < f x :=
    (h.resolve_right (fun h => not_lt.mpr (sub_nonpos.mpr hx.2.le) h.2)).1
  have hx' := hx.2.le.trans hr.1.1.2
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hx.1.le (hc.mono (Icc_subset_Icc_right hx'))
    (show (0:ℝ) ∈ Icc (f a) (f x) from ⟨hneg.le,hu.le⟩)
  exact (hy.2.trans_lt hx.2).not_le (hr.2 (show y ∈ R from ⟨⟨hy.1,hy.2.trans hx'⟩,he⟩))

end
end VortexM2.Lift
