import VortexM2.LiftRecover

open Set MeasureTheory Filter
namespace VortexM2.Lift
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Topology

theorem at_level (e : Cone L U M κ) (hg : G ∈ strip L U) (ht : 0 < t) :
    cutHeight G t ∈ Ioc 0 Real.pi ∧ Cut G (cutHeight G t) t ∧
    ∀ x ∈ Ioc 0 Real.pi, x < cutHeight G t → G x < t := by
  let A := {s : ℝ | s ∈ Ioc 0 Real.pi ∧ t ≤ G s}
  let S := insert Real.pi A
  have hn : S.Nonempty := ⟨_,mem_insert _ _⟩
  have hp : 0 < κ+1 := by linarith [e.kpos]
  let ε := min Real.pi (t/(κ+1))
  have he : 0 < ε := lt_min Real.pi_pos (div_pos ht hp)
  have hl : ε ∈ lowerBounds S := by
    rintro x (rfl|hx)
    · exact min_le_left _ _
    refine (min_le_right _ _).trans ((div_le_iff₀ hp).mpr ?_)
    linarith [(e.cap hg x hx.1).2.2,hx.2,hx.1.1]
  have hf (x : ℝ) (hx : x ∈ Ioc 0 Real.pi) (hr : x < cutHeight G t) : G x < t :=
    lt_of_not_ge (fun hh => hr.not_le (csInf_le ⟨ε,hl⟩ (mem_insert_of_mem _
      (show x ∈ A from ⟨hx,hh⟩))))
  refine ⟨⟨he.trans_le (le_csInf hn hl), csInf_le ⟨ε,hl⟩ (mem_insert _ _)⟩,
    ⟨fun x hx hr => (hf x hx hr).le,?_⟩,hf⟩
  intro x hx hr
  obtain ⟨y,hy,hy'⟩ := exists_lt_of_csInf_lt hn hr
  rcases hy with rfl|hy
  · exact (hy'.not_le hx.2).elim
  exact hy.2.trans (hg.2 hy'.le)

/-- A test controls the residual at the left limit of the angular section.
    This statement includes jumps and requires no vertical derivative bound. -/
theorem test_cut {ts : List ℝ} (e : Cone L U M κ) (hg : G ∈ strip L U)
    (hf : raiseAt m M L U ts G = G) (hc : ContinuousOn U (Icc 0 Real.pi))
    (ht : t ∈ ts) (hp : 0 < t)
    (hu : ∀ d ∈ Ioc 0 Real.pi, Cut G d t → U d ≤ t → H m G d t ≤ 0) :
    H m G (cutHeight G t) t ≤ 0 := by
  obtain ⟨hr,hh,hx⟩ := at_level e hg hp
  let r := cutHeight G t
  rcases le_or_gt (U r) t with h|h
  · exact hu _ hr hh h
  have hi : Ioo 0 r ∈ 𝓝[<] r := Ioo_mem_nhdsLT hr.1
  have hu' : 𝓝[<] r ≤ 𝓝[Icc 0 Real.pi] r := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    exact mem_of_superset hi (fun _ hs => ⟨hs.1.le,hs.2.le.trans hr.2⟩)
  have hr' : r ∈ Icc 0 Real.pi := ⟨hr.1.le,hr.2⟩
  apply le_of_tendsto (((angle m e hg hp.le).1 r hr').tendsto.mono_left hu')
  filter_upwards [hi,(((hc r hr').tendsto.mono_left hu').eventually (lt_mem_nhds h))]
    with x hx' h'
  have hs : x ∈ Ioc 0 Real.pi := ⟨hx'.1,hx'.2.le.trans hr.2⟩
  exact test_nonpos hf hs ht (le_of_lt h') (hx x hs hx'.2)

end
end VortexM2.Lift
