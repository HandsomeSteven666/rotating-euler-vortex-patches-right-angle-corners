import VortexM2.CalyxTransform

open Filter Set
namespace VortexM2.Calyx
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def a0 : ℤ := -3319571626376942779949680646671218
def b0 : ℤ := 1872725232157884848580815682548878
def firstTable := 0x305083f122a9ce1daf8d23e795853c5c3697d188c28d4f8ad5d4ee953ca283fe413355d43df22d54e91e51c4aac952c7c6818e1c4f50328f3c0ea277f03c22e0a794a0767efaa7c56c8edacca680f8d9fcdea6c599f4c523cee18fd2d929d4c1f9305ca9c5334e5034aaf6bbf9795c9167140074644496de919f6e7ddd5f832f09da0a657fb59dfdc12da98ecdb51a3f84930f63e0c6a7b9cacf7027766fff6d85d5da0965f87d9ae5ef3797c838b0d018c13729ceedb6da8df7142625f38eb266cac3fc9bc2805f9cf651b1af755a8683d648adaf69d6b230b2416d2b8084cda01df6bceb9a348abe1c6b6b07fbbf8f8946be40c55290a8d40737c29775bd39a37d7b3e3e76192633459a831934abf4ce78174c38bdbb42effb59e74f369239399403d616d2ff268cb8ec6bdcf01933f66d8f95180a341800ee4ed612bf2b4f932ea91a8ff6d3314d689f67ebf1c8c71c06a9e8214d7ecdfe11f01681b43b18a61f67a071c9ff9b96f706ac1c03202cbf318ba210c2aa83f21766ccddd3ceced8eb

set_option exponentiation.threshold 16384 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem table0 : check a0 b0 (codes 2 0) 84 firstTable = true := by decide +kernel

end
end VortexM2.Calyx
