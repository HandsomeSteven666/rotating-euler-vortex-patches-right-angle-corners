import VortexM2.GlobalQFold

open Set MeasureTheory Filter
namespace VortexM2.GlobalQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Fine (scale scale_pos)
variable {k n j : ℕ} {A L : Poly} {c : List ℕ}

def lift (d : ℤ) : Poly → Poly
  | [] => []
  | a::p => (a*d) :: lift (192*d) p

def coeff (A : Poly) := lift 1 (FastQ.unpack 97 (Atlas.raw A 0))
def digits (A : Poly) := (coeff A).map (fun v : ℤ => (v+(bias:ℤ)).toNat)
def den (A : Poly) : ℤ := 96*Atlas.base A

def test (A : Poly) := decide (weights (digits A) = coeff A ∧ (4:ℤ)*scale ≤ den A)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem test2 : test Density.a2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem test3 : test Density.a3 = true := by decide +kernel

theorem lift_val (L : Poly) (d : ℤ) (x : ℝ) :
    val (lift d L) x = d * val L (192*x) := by
  induction L generalizing d with
  | nil => simp [lift,val]
  | cons a p ih =>
    rw [lift,val,val,ih]
    push_cast
    ring

end
end VortexM2.GlobalQ
