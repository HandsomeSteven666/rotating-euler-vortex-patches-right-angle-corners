import VortexM2.RelayRounding

open Set MeasureTheory Filter
namespace VortexM2.Relay
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}

variable {q : Grid a b} {r₀ : ℤ} {r₁ : ℕ → ℤ}

structure Valid (q : Grid a b) : Prop where
  pos : 0 < a
  last : b ≤ Real.pi
  room : ∀ i, i < q.count → Room (q.edge i) (q.edge (i+1))

structure Run (q : Grid a b) (m : ℕ) (F : ℝ → ℝ) (j : ℕ) (base : ℤ) (v : ℕ → ℤ) : Prop where
  init : v 0 = base
  step : ∀ n, n < q.count →
    let i := q.count-(n+1)
    |advance m F j (q.edge i) (q.edge (i+1)) (decode (v n)) - decode (v (n+1))| ≤ tick

def build (q : Grid a b) (m : ℕ) (F : ℝ → ℝ) (j : ℕ) (base : ℤ) : ℕ → ℤ
  | 0 => base
  | n+1 => let i := q.count-(n+1)
           code (advance m F j (q.edge i) (q.edge (i+1)) (decode (build q m F j base n)))

theorem build_ok (q : Grid a b) (m : ℕ) (F : ℝ → ℝ) (j : ℕ) (base : ℤ) :
    Run q m F j base (build q m F j base) := by
  refine ⟨rfl,fun n _ => ?_⟩
  rw [build]
  exact code_ok _

variable (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
  (hm : m ∈ Icc 2 3) (hj : j ≤ 30)
include ht hg hm hj

theorem Run.valid (hr : Run q m F j r₀ r₁) (hq : Valid q)
    (hx : Accurate m F j b (decode r₀) k) (hn : n ≤ q.count) :
    Accurate m F j (q.edge (q.count-n)) (decode (r₁ n)) (k+n) := by
  induction n with
  | zero => rw [Nat.sub_zero,q.stop,hr.init,Nat.add_zero]; exact hx
  | succ n ih =>
    let i := q.count-(n+1)
    have hi : i < q.count := by unfold i;omega
    have hh := hq.pos.trans_le (q.left i)
    have hu := (q.right hi).trans hq.last
    have hm' := ih (by omega)
    rw [show q.count-n = i+1 by unfold i;omega] at hm'
    have he := hm'.next ht hg hm hj hh (q.order (Nat.le_succ i)) hu (hq.room i hi)
    exact he.round (hr.step n hn)

end
end VortexM2.Relay
