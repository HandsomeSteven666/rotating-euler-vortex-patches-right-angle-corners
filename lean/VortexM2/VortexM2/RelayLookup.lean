import VortexM2.RelayRun
import VortexM2.RelaySearch

open Set MeasureTheory Filter
namespace VortexM2.Relay
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}

variable {q : Grid a b} {r₀ : ℤ} {r₁ : ℕ → ℤ}

def lookup (q : Grid a b) (m : ℕ) (F : ℝ → ℝ) (j : ℕ) (v : ℕ → ℤ) (h : ℝ) : ℝ :=
  let i := findCell q h 0 q.count 15
  advance m F j h (q.edge (i+1)) (decode (v (q.count-(i+1))))

variable (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
  (hm : m ∈ Icc 2 3) (hj : j ≤ 30)
include ht hg hm hj

theorem Run.finish (hr : Run q m F j r₀ r₁) (hq : Valid q)
    (hx : Accurate m F j b (decode r₀) k) :
    Accurate m F j a (decode (r₁ q.count)) (k+q.count) := by
  have he := hr.valid ht hg hm hj hq hx le_rfl
  rwa [Nat.sub_self,q.start] at he

theorem Run.error (hr : Run q m F j r₀ r₁) (hq : Valid q)
    (hx : Accurate m F j b (decode r₀) k) (hn : 0 < q.count) (hs : k+q.count ≤ 31284)
    (ha : a ≤ h) (hh : h ≤ b) :
    |moment m F h j - lookup q m F j r₁ h| ≤ 4*modeUnit := by
  let i := findCell q h 0 q.count 15
  have hi : i < q.count ∧ Hit q h i := search_grid q hn (by omega) ha hh
  have hp := hq.pos.trans_le ha
  have hv := hr.valid ht hg hm hj hq hx (Nat.sub_le q.count (i+1))
  rw [Nat.sub_sub_self (show i+1 ≤ q.count from hi.1)] at hv
  have he := hv.next ht hg hm hj hp hi.2.2 ((q.right hi.1).trans hq.last)
    ((hq.room i hi.1).trim hi.2.1)
  exact accurate_limit he hp.le (by omega)

end
end VortexM2.Relay
