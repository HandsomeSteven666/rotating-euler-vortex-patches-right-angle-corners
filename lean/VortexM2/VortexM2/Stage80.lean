import VortexM2.Stage79
import VortexM2.ExchangeOperators
import VortexM2.ExchangeTail
import VortexM2.BoxesTo66

namespace VortexM2

theorem plane_points_complete :
    (∀ j < 176, Batch.Second j) ∧ (∀ j < 176, Batch.Third j) :=
  ⟨Batch.second176, Batch.third176⟩

theorem fixed_panels_complete :
    PlaneFit.Fixed 2 initialNewtonProfile Density.h2 residualCap PlaneFit.a2 PlaneFit.b2 ∧
    PlaneFit.Fixed 3 Solo.F Density.h3 (24/100000000000) PlaneFit.a3 PlaneFit.b3 :=
  ⟨ScaleExp.fixed_two (Boxes.test2 Boxes.close2N66),
    ScaleExp.fixed_three (Boxes.test3 Boxes.close3N66)⟩

theorem common_area_complete :
    |BoundaryLog.areaMean 2 initialNewtonProfile - BoundaryLog.target 2 Boxes.u2| ≤ BoundaryLog.slack ∧
    |BoundaryLog.areaMean 3 Solo.F - BoundaryLog.target 3 Boxes.u3| ≤ BoundaryLog.slack :=
  ⟨BoundaryLog.mean2 Boxes.close2N66,BoundaryLog.mean3 Boxes.close3N66⟩

theorem corner_residual_two {d : ℝ} (hd : d ∈ Set.Ioc 0 Real.pi)
    (hL : 128 ≤ endpointWeight d) :
    |Low.traceF 2 initialNewtonProfile d| ≤ residualCap :=
  Exchange.corner_bound Bridge.frame2 Flat.lip2 (Or.inl rfl) le_rfl
    (Exchange.flat_two Boxes.close2N66) hd hL

theorem corner_residual_three {d : ℝ} (hd : d ∈ Set.Ioc 0 Real.pi)
    (hL : 128 ≤ endpointWeight d) :
    |Low.traceF 3 Solo.F d| ≤ 24/100000000000 :=
  Exchange.corner_bound Bridge.frame3 Flat.lip3 (Or.inr rfl) (by norm_num [residualCap])
    (Exchange.flat_three Boxes.close3N66) hd hL

theorem strict_all_of_tables
    (hr : PanelTrace.Adaptive 2 initialNewtonProfile Boxes.u2 (212/10^15))
    (hb : Exchange.Operator2)
    (ht : PanelTrace.Adaptive 3 Solo.F Boxes.u3 (238/10^12))
    (hz : Exchange.Operator3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  Exchange.complete_rows
    (PanelTrace.adaptive_two Boxes.close2N66 hr) Boxes.close2N66 hb
    (PanelTrace.adaptive_three Boxes.close3N66 ht) Boxes.close3N66 hz m hm


theorem strict_all_of_tables_layout
    (hr : PanelTrace.LayoutTest 2 initialNewtonProfile Boxes.u2 (212/10^15))
    (hb : Exchange.Operator2)
    (ht : PanelTrace.LayoutTest 3 Solo.F Boxes.u3 (238/10^12))
    (hz : Exchange.Operator3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_tables (PanelTrace.of_layout hr) hb (PanelTrace.of_layout ht) hz m hm


theorem strict_all_of_tables_models
    (hr : PanelTrace.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hb : Exchange.Operator2)
    (ht : PanelTrace.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hz : Exchange.Operator3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  Exchange.complete_rows
    (PanelTrace.models_two Boxes.close2N66 hr) Boxes.close2N66 hb
    (PanelTrace.models_three Boxes.close3N66 ht) Boxes.close3N66 hz m hm

#check strict_ge_four
#check Exchange.price_checked
#check Exchange.rate_two
#check Exchange.rate_three
#check Exchange.bias_two
#check Exchange.bias_three
#check Exchange.divisor_floor
#check Exchange.stable_two
#check Exchange.stable_three
#check Exchange.complete_rows
#check Boxes.close2N66
#check Boxes.close3N66
#check plane_points_complete
#check fixed_panels_complete
#check common_area_complete
#check corner_residual_two
#check corner_residual_three
#check strict_all_of_tables
#check strict_all_of_tables_layout
#check strict_all_of_tables_models
#print axioms strict_ge_four
#print axioms Exchange.price_checked
#print axioms Exchange.rate_two
#print axioms Exchange.rate_three
#print axioms Exchange.bias_two
#print axioms Exchange.bias_three
#print axioms Exchange.divisor_floor
#print axioms Exchange.stable_two
#print axioms Exchange.stable_three
#print axioms Exchange.complete_rows
#print axioms Boxes.close2N66
#print axioms Boxes.close3N66
#print axioms plane_points_complete
#print axioms fixed_panels_complete
#print axioms common_area_complete
#print axioms corner_residual_two
#print axioms corner_residual_three
#print axioms strict_all_of_tables
#print axioms strict_all_of_tables_layout
#print axioms strict_all_of_tables_models

end VortexM2
