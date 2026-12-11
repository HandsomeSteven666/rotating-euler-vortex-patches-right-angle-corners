import VortexM2.RatSampleQuadrature
import VortexM2.RatTraceNodeCheck0
import VortexM2.RatTraceNodeCheck1
import VortexM2.RatTraceNodeCheck2
import VortexM2.RatTraceNodeCheck3
import VortexM2.RatTraceNodeCheck4
import VortexM2.RatTraceNodeCheck5
import VortexM2.RatTraceNodeCheck6
import VortexM2.RatTraceNodeCheck7
import VortexM2.RatTraceNodeCheck8
import VortexM2.RatTraceNodeCheck9
import VortexM2.RatTraceNodeCheck10
import VortexM2.RatTraceNodeCheck11
import VortexM2.RatTraceNodeCheck12
import VortexM2.RatTraceNodeCheck13
import VortexM2.RatTraceNodeCheck14
import VortexM2.RatTraceNodeCheck15
import VortexM2.RatTraceNodeCheck16
import VortexM2.RatTraceNodeCheck17
import VortexM2.RatTraceNodeCheck18
import VortexM2.RatTraceNodeCheck19
import VortexM2.RatTraceNodeCheck20
import VortexM2.RatTraceNodeCheck21
import VortexM2.RatTraceNodeCheck22
import VortexM2.RatTraceNodeCheck23
import VortexM2.RatTraceNodeCheck24
import VortexM2.RatTraceNodeCheck25
import VortexM2.RatTraceNodeCheck26
import VortexM2.RatTraceNodeCheck27
import VortexM2.RatTraceNodeCheck28
import VortexM2.RatTraceNodeCheck29
import VortexM2.RatTraceNodeCheck30
import VortexM2.RatTraceNodeCheck31

namespace VortexM2
theorem sourceTraceConditions_all (i : Fin 32) : SourceTraceConditions i := by
  fin_cases i
  · exact ratTraceNodeCheck0
  · exact ratTraceNodeCheck1
  · exact ratTraceNodeCheck2
  · exact ratTraceNodeCheck3
  · exact ratTraceNodeCheck4
  · exact ratTraceNodeCheck5
  · exact ratTraceNodeCheck6
  · exact ratTraceNodeCheck7
  · exact ratTraceNodeCheck8
  · exact ratTraceNodeCheck9
  · exact ratTraceNodeCheck10
  · exact ratTraceNodeCheck11
  · exact ratTraceNodeCheck12
  · exact ratTraceNodeCheck13
  · exact ratTraceNodeCheck14
  · exact ratTraceNodeCheck15
  · exact ratTraceNodeCheck16
  · exact ratTraceNodeCheck17
  · exact ratTraceNodeCheck18
  · exact ratTraceNodeCheck19
  · exact ratTraceNodeCheck20
  · exact ratTraceNodeCheck21
  · exact ratTraceNodeCheck22
  · exact ratTraceNodeCheck23
  · exact ratTraceNodeCheck24
  · exact ratTraceNodeCheck25
  · exact ratTraceNodeCheck26
  · exact ratTraceNodeCheck27
  · exact ratTraceNodeCheck28
  · exact ratTraceNodeCheck29
  · exact ratTraceNodeCheck30
  · exact ratTraceNodeCheck31

theorem sampledIntegralGrid_checked : sampledIntegralGrid.Encloses sampledIntegral :=
  sampledIntegralGrid_sound sourceTraceConditions_all

#print axioms sampledIntegralGrid_checked
end VortexM2
