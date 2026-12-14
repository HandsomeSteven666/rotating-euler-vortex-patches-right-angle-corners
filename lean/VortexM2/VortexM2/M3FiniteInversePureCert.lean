import VortexM2.PackedM3
import VortexM2.DirectRowCheck

namespace VortexM2
open FiniteCert

abbrev m3Abs := absZ
abbrev m3DotAux := dotAux
abbrev m3Dot := directDot
abbrev m3RowNormAux := normAux
abbrev m3RowDebtAux := debtAux
abbrev m3RowCheckAux := checkAux M3.d
abbrev m3CheckAll128Aux := directCheck M3.d M3.b

def m3All128WoodburyAndDensityOK : Bool := directCheck M3.d M3.b 128

theorem m3_all128_woodbury_and_density_cert : m3All128WoodburyAndDensityOK = true :=
  Checked.direct M3.checked (n := 128) (Nat.le_refl 128)

theorem m3_signed_moment_bounds (i : Fin 128) : Bounds M3.d M3.b i.val :=
  M3.checked.bounds i.isLt

#print axioms m3_all128_woodbury_and_density_cert
#print axioms m3_signed_moment_bounds
end VortexM2
