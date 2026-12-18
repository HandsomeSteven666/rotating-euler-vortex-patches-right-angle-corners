import VortexM2.CalyxChart
import VortexM2.CalyxFirst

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

def entry (m : ℕ) := if m = 2 then Boxes.u2 else Boxes.u3
def limit (m : ℕ) : ℤ := if m = 2 then 4 else 10000

structure Bundle where
  tab : ℕ
  rot : ℕ
  err : ℕ

def packed (w : ℕ) := Frond.cheb field 76 (row w)
def residue (m : ℕ) (b : Bundle) := Block.plus field
  (Block.plus field ((packed b.tab).scale (m*2^205))
    (((packed b.rot).times (packed b.rot)).scale (2*entry m)))
  ((packed b.err).scale (-(m*2^237)))

def audit (m : ℕ) (b : Bundle) :=
  decide (10^13*Density.mass (row b.err) ≤ limit m*2^76) &&
    Block.test field 305 (2^241) (residue m b)

def validTable (m i : ℕ) (q : Chart) (b : Bundle) :=
  decide (Density.mass (codes m i) ≤ 32*2^84) &&
    check q.a q.b (codes m i) 84 b.tab

def validRot (m j : ℕ) (q : Chart) (b : Bundle) :=
  check q.c q.d (Petal.entries (Petal.im m j)) 120 b.rot

def test (m i j : ℕ) (q : Chart) (b : Bundle) :=
  validTable m i q b && validRot m j q b && audit m b

theorem packed_ok (w : ℕ) :
    Exact field (packed w) (fun x => 2^109*image w x) := by
  have hh : (row w).length ≤ 76+1 := Frond.length _ _
  apply (Frond.exact_cheb field hh).congr
  intro x
  rw [image]
  ring

def correction (b : Bundle) := value (row b.err) 76

theorem packed_err (b : Bundle) :
    Exact field (packed b.err) (fun x => 2^77*correction b x) := by
  have hh : (row b.err).length ≤ 76+1 := Frond.length _ _
  apply (Frond.exact_cheb field hh).congr
  intro x
  rw [correction,value]
  ring

def total (m : ℕ) (b : Bundle) (x : ℝ) :=
  image b.tab x+(image b.rot x)^2*BoundaryLog.target m (entry m)

theorem total_ok (hm : m ∈ Icc 2 3) (b : Bundle) :
    Exact field (residue m b) (fun x => m*2^314*(total m b x-correction b x)) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by have := hm.1; omega)
  apply ((((packed_ok b.tab).scale _).plus
    (((packed_ok b.rot).times (packed_ok b.rot)).scale _)).plus
      ((packed_err b).scale _)).congr
  intro x
  rw [total,BoundaryLog.target,Tail.rate]
  push_cast
  field_simp
  ring

end
end VortexM2.Calyx
