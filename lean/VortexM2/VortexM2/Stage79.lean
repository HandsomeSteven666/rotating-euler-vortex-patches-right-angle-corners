import VortexM2.Stage78
import VortexM2.ExchangeEntry
import VortexM2.ExchangeTests
import VortexM2.BoxesTo62

namespace VortexM2

theorem strict_all_of_exchange
    (hr : PanelTrace.Adaptive 2 initialNewtonProfile Boxes.u2 (212/10^15))
    (hc : Boxes.Rest2N62)
    (hb : Exchange.Panels2)
    (ht : PanelTrace.Adaptive 3 Solo.F Boxes.u3 (238/10^12))
    (hd : Boxes.Rest3N62)
    (hz : Exchange.Panels3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  Exchange.close
    (PanelTrace.adaptive_two (Boxes.close2N62 hc) hr) (Boxes.close2N62 hc) (Exchange.two hb)
    (PanelTrace.adaptive_three (Boxes.close3N62 hd) ht) (Boxes.close3N62 hd) (Exchange.three hz) m hm


theorem strict_all_of_exchange_layout
    (hr : PanelTrace.LayoutTest 2 initialNewtonProfile Boxes.u2 (212/10^15))
    (hc : Boxes.Rest2N62)
    (hb : Exchange.Panels2)
    (ht : PanelTrace.LayoutTest 3 Solo.F Boxes.u3 (238/10^12))
    (hd : Boxes.Rest3N62)
    (hz : Exchange.Panels3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_exchange (PanelTrace.of_layout hr) hc hb (PanelTrace.of_layout ht) hd hz m hm


theorem strict_all_of_exchange_models
    (hr : PanelTrace.Models 2 initialNewtonProfile Boxes.u2 (212/10^15) (2/10^17))
    (hc : Boxes.Rest2N62)
    (hb : Exchange.Panels2)
    (ht : PanelTrace.Models 3 Solo.F Boxes.u3 (238/10^12) (2/10^14))
    (hd : Boxes.Rest3N62)
    (hz : Exchange.Panels3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  Exchange.close
    (PanelTrace.models_two (Boxes.close2N62 hc) hr) (Boxes.close2N62 hc) (Exchange.two hb)
    (PanelTrace.models_three (Boxes.close3N62 hd) ht) (Boxes.close3N62 hd) (Exchange.three hz) m hm

#check strict_ge_four
#check Exchange.cover_mass
#check Exchange.support
#check Exchange.decompose
#check Exchange.local_error
#check Exchange.Enclosed.bound
#check Exchange.Table.integral
#check Exchange.sum_adjacent
#check Exchange.row_bound
#check Exchange.two
#check Exchange.three
#check Exchange.close
#check Boxes.head2N62
#check Boxes.head3N62
#check strict_all_of_exchange
#check strict_all_of_exchange_layout
#check strict_all_of_exchange_models
#print axioms strict_ge_four
#print axioms Exchange.cover_mass
#print axioms Exchange.support
#print axioms Exchange.decompose
#print axioms Exchange.local_error
#print axioms Exchange.Enclosed.bound
#print axioms Exchange.Table.integral
#print axioms Exchange.sum_adjacent
#print axioms Exchange.row_bound
#print axioms Exchange.two
#print axioms Exchange.three
#print axioms Exchange.close
#print axioms Boxes.head2N62
#print axioms Boxes.head3N62
#print axioms strict_all_of_exchange
#print axioms strict_all_of_exchange_layout
#print axioms strict_all_of_exchange_models

end VortexM2
