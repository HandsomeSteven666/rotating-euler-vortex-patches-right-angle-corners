import VortexM2.PackedM4
import VortexM2.DirectRowCheck

namespace VortexM2
open FiniteCert

abbrev m4Abs := absZ
abbrev m4DotAux := dotAux
abbrev m4Dot := directDot
abbrev m4RowNormAux := normAux
abbrev m4RowDebtAux := debtAux
abbrev m4RowCheckAux := checkAux M4.d
abbrev m4CheckAll128Aux := directCheck M4.d M4.b

def m4All128WoodburyAndDensityOK : Bool := directCheck M4.d M4.b 128

theorem m4_all128_woodbury_and_density_cert : m4All128WoodburyAndDensityOK = true :=
  Checked.direct M4.checked (n := 128) (Nat.le_refl 128)

theorem m4_signed_moment_bounds (i : Fin 128) : Bounds M4.d M4.b i.val :=
  M4.checked.bounds i.isLt

#print axioms m4_all128_woodbury_and_density_cert
#print axioms m4_signed_moment_bounds
end VortexM2
