import VortexM2.RelayCache
import VortexM2.LensCounts

open Set MeasureTheory Filter
namespace VortexM2.Relay
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}

open PanelTrace VortexM2.Lens

def setup := late.count + early.count

def visits (active : ℕ → Prop) [DecidablePred active] (n : ℕ) :=
  setup + ∑ i ∈ Finset.range n, if active i then 1 else 0

theorem visits_bound (m : ℕ) (active : ℕ → Prop) [DecidablePred active] :
    visits active (size m schedule.count) ≤ 31284 + size m schedule.count := by
  have he : setup = 31284 := by rw [setup,late_count,early_count]
  have hp : ∀ i, (if active i then 1 else 0) ≤ 1 := by intro i;split <;> decide
  rw [visits,he]
  exact Nat.add_le_add_left ((Finset.sum_le_sum (fun i _ => hp i)).trans_eq
    (by rw [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one])) _

theorem visits_total (two three : ℕ → Prop) [DecidablePred two] [DecidablePred three] :
    visits two (size 2 schedule.count) + visits three (size 3 schedule.count) ≤ 584792 := by
  refine (Nat.add_le_add (visits_bound 2 two) (visits_bound 3 three)).trans ?_
  rw [nodes.1,nodes.2.1]

end
end VortexM2.Relay
