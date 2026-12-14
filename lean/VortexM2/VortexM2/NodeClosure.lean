import VortexM2.NodeChecks
import VortexM2.NodeSound
import VortexM2.TracePrefix

namespace VortexM2.Nodes
open Set TracePanel RootGrid
noncomputable section

/-- For new quadrature runs it suffices to integrate from 2⁻⁹⁰⁰ onwards.
The extra term accounts for the omitted source prefix in node units. -/
def Truncated (s : Samples) (p : Panel) :=
  ∀ j < p.coeffs.length,
    |(10:ℝ)^23 * (Prefix.rest ∘ param p) (node p.coeffs.length j) - mid s j| +
      1/10^77 ≤ rad s j

theorem recover {s : Samples} {p : Panel} (hp : p ∈ panels) (h : Truncated s p) :
    Encloses s p.coeffs.length (fullTraceAt ∘ param p) := by
  intro i hi
  let x := node p.coeffs.length i
  let A := (fullTraceAt ∘ param p) x
  let B := (Prefix.rest ∘ param p) x
  have ha : |A-B| ≤ 1/10^100 := Prefix.all_nodes hp hi
  have hb : |(10:ℝ)^23*B - mid s i| + 1/10^77 ≤ rad s i := h i hi
  change |(10:ℝ)^23*A - mid s i| ≤ _
  rw [show (10:ℝ)^23*A - mid s i = ((10:ℝ)^23*B - mid s i) + 10^23*(A-B) by ring]
  apply (abs_add_le _ _).trans
  apply le_trans _ hb
  apply add_le_add le_rfl
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<10^23)]
  exact (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (10:ℝ)^23)).trans (by norm_num)

/-- The samples are paired positionally with the panels. Either the full
integral or the shortened integral with its explicit allowance is sufficient. -/
def Physical : List Samples → List Panel → Prop
  | [], [] => True
  | s::ss, p::ps =>
    (Encloses s p.coeffs.length (fullTraceAt ∘ param p) ∨ Truncated s p) ∧ Physical ss ps
  | _, _ => False

theorem recover_all {ss : List Samples} {ps : List Panel}
    (hc : checkPanels tables ss ps = true) (h : Physical ss ps) :
    ∀ p ∈ ps, p ∈ panels → Targets p.coeffs (fullTraceAt ∘ param p) := by
  induction ss generalizing ps with
  | nil =>
    cases ps with
    | nil => simp
    | cons p ps => contradiction
  | cons a ss ih =>
    cases ps with
    | nil => simp
    | cons q ps =>
      rw [checkPanels,Bool.and_eq_true] at hc
      rw [Physical] at h
      intro p hp hq
      rcases List.mem_cons.mp hp with rfl|hr
      · exact targets hc.1 (h.1.elim id (recover hq))
      exact ih hc.2 h.2 p hr hq

structure Inputs : Prop where
  regular : Physical regular panels
  extensions : ∀ p ∈ panels, Extension unitAnnulus p.majorant (fullTraceAt ∘ param p)
  tail : Encloses endSamples ends.length M2Tail.scaled
  analytic : Extension MellinEllipse.unitAnnulus 1000000 M2Tail.scaled
  physical : ∀ d ∈ Ioc (0:ℝ) M2Tail.dStar,
    |initialNewtonTrace d/d^2 - M2Tail.model (M2Tail.w d)| ≤ M2Tail.reductionError d

theorem Inputs.regular_trace (h : Inputs) : RegularTraceInputs :=
  fun p hp => ⟨h.extensions p hp, recover_all regular_ok h.regular p hp hp⟩

theorem Inputs.endpoint (h : Inputs) : M2Tail.Estimates :=
  ⟨h.physical,h.analytic,targets endpoint_ok h.tail⟩

theorem residual (h : Inputs) : ‖newCenter_residualExtension 0‖ ≤ residualCap :=
  m2_residual_norm h.regular_trace h.endpoint

#print axioms residual
end
end VortexM2.Nodes
