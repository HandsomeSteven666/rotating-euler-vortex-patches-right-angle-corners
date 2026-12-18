import VortexM2.AucubaWide

open Set hiding prod
namespace VortexM2.Aucuba
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load Exact shape sheet select)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y t a₀ b₀ h l ε δ : ℝ} {v₀ : Grid} {Z W X Y : ℂ}

namespace Compact
open Ginkgo (Pair Tile weight velocity nPart mPart)
open Tamarix (masks panels approx)

def lead (m j : ℕ) (z w : Tile) :=
  let diff := ((rate 8 z.d).scale 32).sub ((packed 8 z.d).scale (if j = 7 then weight j else 0))
  ((input 8 (panels m j).v (masks m j).v).times diff).sub
    (((packed 8 w.d).lift 112).scale (weight j))
def cross (m j : ℕ) (z a w : Tile) :=
  ((input 8 (panels m j).u (masks m j).u).rot.times (packed 8 z.d)).sub
    (((packed 8 a.h).sub (packed 8 w.d)).lift 112)
def correct (m j : ℕ) (z w : Tile) :=
  let h := packed 8 z.h
  let e : Code 8 := ⟨one 8 (panels m j).e (masks m j).e,Cedar.scalar 0⟩
  let a := (((packed 8 w.h).sub h).scale (weight j)).sub ((rate 8 z.h).scale 32)
  (a.lift 112).sub ((e.rot.times h).scale (weight j))

theorem lead_ok (m j : ℕ) (z w : Tile) :
    Rep (lead m j z w) 208 (fun x y => (weight j:ℂ)*((approx m j x y).v*
      Laurel.diff j (z.d.val x y) (Ginkgo.velocity j z.d x y)-w.d.val x y)) := by
  have hv := (input_ok 8 (panels m j).v (masks m j).v).times (delta_ok j 8 z.d)
  apply (hv.sub (((packed_ok 8 w.d).raise 112).scale (weight j))).congr
  intro x y
  simp only [approx,Linden.state]
  ring

theorem cross_ok (m j : ℕ) (z a w : Tile) :
    Rep (cross m j z a w) 208 (fun x y => 2*Complex.I*(approx m j x y).u*z.d.val x y-
      (a.h.val x y-w.d.val x y)) :=
  ((input_ok 8 (panels m j).u (masks m j).u).rot.times (packed_ok 8 z.d)).sub
    (((packed_ok 8 a.h).sub (packed_ok 8 w.d)).raise 112)

theorem correct_ok (m j : ℕ) (z w : Tile) :
    Rep (correct m j z w) 208 (fun x y => (weight j:ℂ)*(w.h.val x y-
      (z.h.val x y+Ginkgo.velocity j z.h x y+2*Complex.I*(approx m j x y).e*z.h.val x y))) := by
  have he : Rep (⟨one 8 (panels m j).e (masks m j).e,Cedar.scalar 0⟩ : Code 8) 112
      (fun x y => (approx m j x y).e) := by
    refine ⟨one_ok 8 _ _,?_⟩
    apply (Cedar.scalar_ok _ _ 0).congr
    intro x y
    simp [approx,Linden.state]
  have ha := ((((packed_ok 8 w.h).sub (packed_ok 8 z.h)).scale (weight j)).sub
    (rate32_ok 8 z.h)).raise 112
  apply (ha.sub ((he.rot.times (packed_ok 8 z.h)).scale (weight j))).congr
  intro x y
  unfold Ginkgo.velocity
  field_simp [Ginkgo.nonzero j,Ginkgo.nonzero 8]
  ring

end Compact

open Ginkgo (Tile packed packed_ok Rep)
open Tamarix (approx)

def reduced (m j : ℕ) (p : Bool) (a w : Tile) :=
  let r := ((base m j).lift 217).plus ((mixed m j p).times (packed (idx j) a.d))
  r.sub ((packed (idx j) w.h).lift 233)

theorem reduced_ok (m j : ℕ) (p : Bool) (a w : Tile) :
    Rep (reduced m j p a w) 329 (fun x y => 2+(approx m j x y).u+
      (Laurel.Xval j x*(approx m j x y).v+Laurel.Yval j x*Tamarix.turn m p y)*a.d.val x y-
      w.h.val x y) :=
  (((base_ok m j).raise 217).plus
    (((vpart_ok m j).plus (basis_ok m j p)).times (packed_ok (idx j) a.d))).sub
      ((packed_ok (idx j) w.h).raise 233)

end
end VortexM2.Aucuba
