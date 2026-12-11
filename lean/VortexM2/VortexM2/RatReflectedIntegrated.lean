import VortexM2.RatReflectedQuadrature
import VortexM2.RatSampleIntegrated
import VortexM2.RatReflectedNodeCheck0
import VortexM2.RatReflectedNodeCheck1
import VortexM2.RatReflectedNodeCheck2
import VortexM2.RatReflectedNodeCheck3
import VortexM2.RatReflectedNodeCheck4
import VortexM2.RatReflectedNodeCheck5
import VortexM2.RatReflectedNodeCheck6
import VortexM2.RatReflectedNodeCheck7
import VortexM2.RatReflectedNodeCheck8
import VortexM2.RatReflectedNodeCheck9
import VortexM2.RatReflectedNodeCheck10
import VortexM2.RatReflectedNodeCheck11
import VortexM2.RatReflectedNodeCheck12
import VortexM2.RatReflectedNodeCheck13
import VortexM2.RatReflectedNodeCheck14
import VortexM2.RatReflectedNodeCheck15
import VortexM2.RatReflectedNodeCheck16
import VortexM2.RatReflectedNodeCheck17
import VortexM2.RatReflectedNodeCheck18
import VortexM2.RatReflectedNodeCheck19
import VortexM2.RatReflectedNodeCheck20
import VortexM2.RatReflectedNodeCheck21
import VortexM2.RatReflectedNodeCheck22
import VortexM2.RatReflectedNodeCheck23
import VortexM2.RatReflectedNodeCheck24
import VortexM2.RatReflectedNodeCheck25
import VortexM2.RatReflectedNodeCheck26
import VortexM2.RatReflectedNodeCheck27
import VortexM2.RatReflectedNodeCheck28
import VortexM2.RatReflectedNodeCheck29
import VortexM2.RatReflectedNodeCheck30
import VortexM2.RatReflectedNodeCheck31

namespace VortexM2
open RatInterval

theorem all_reflected_condition (i : Fin 32) : reflectedConditions i := by
  fin_cases i
  · exact ratReflectedCheck0
  · exact ratReflectedCheck1
  · exact ratReflectedCheck2
  · exact ratReflectedCheck3
  · exact ratReflectedCheck4
  · exact ratReflectedCheck5
  · exact ratReflectedCheck6
  · exact ratReflectedCheck7
  · exact ratReflectedCheck8
  · exact ratReflectedCheck9
  · exact ratReflectedCheck10
  · exact ratReflectedCheck11
  · exact ratReflectedCheck12
  · exact ratReflectedCheck13
  · exact ratReflectedCheck14
  · exact ratReflectedCheck15
  · exact ratReflectedCheck16
  · exact ratReflectedCheck17
  · exact ratReflectedCheck18
  · exact ratReflectedCheck19
  · exact ratReflectedCheck20
  · exact ratReflectedCheck21
  · exact ratReflectedCheck22
  · exact ratReflectedCheck23
  · exact ratReflectedCheck24
  · exact ratReflectedCheck25
  · exact ratReflectedCheck26
  · exact ratReflectedCheck27
  · exact ratReflectedCheck28
  · exact ratReflectedCheck29
  · exact ratReflectedCheck30
  · exact ratReflectedCheck31

theorem reflectedSampledIntegral_certified :
    reflectedSampledIntegralGrid.Encloses reflectedSampledIntegral :=
  reflectedSampledIntegralGrid_sound sourceTraceConditions_all all_reflected_condition

#print axioms reflectedSampledIntegral_certified
end VortexM2

