import VortexM2.GradedModels
import VortexM2.CanopyBudget

open Set MeasureTheory Filter
namespace VortexM2.Graded
noncomputable section
open Sector BoundaryLog
variable {d s t a b c r L M x y z u v h e : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}

open VortexM2.Lens (schedule size)

/-- Count all four density contributions, including zero-length pieces.
There is no quadrature in the late lookup branch after preprocessing. -/
def sites (L : ℝ) : ℕ := if L < 78 then 4*mesh.count*32 else 0

def work (m i : ℕ) :=
  ∑ j ∈ Finset.range (VortexM2.Lens.count m i), sites (level m i j)

def cost (m n : ℕ) := ∑ i ∈ Finset.range n, work m i

theorem upper (m i : ℕ) : work m i ≤ 1536 * VortexM2.Lens.count m i := by
  have he (j : ℕ) : sites (level m i j) ≤ 1536 := by
    unfold sites
    split <;> decide
  exact (Finset.sum_le_sum (s:=Finset.range (VortexM2.Lens.count m i)) (fun j _ => he j)).trans_eq
    (by rw [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_comm])

theorem skipped (m : ℕ) (hi : 1010 ≤ i) : work m i = 0 :=
  Finset.sum_eq_zero fun j _ => if_neg (not_lt.mpr (late hi m j))

theorem partial_cost (m n : ℕ) : cost m n ≤ 1536 * VortexM2.Lens.size m n := by
  induction n with
  | zero => simp [cost,VortexM2.Lens.size]
  | succ n ih =>
    rw [cost,Finset.sum_range_succ,VortexM2.Lens.size,Nat.mul_add]
    exact Nat.add_le_add ih (upper m n)

theorem truncate (m : ℕ) (hn : 1010 ≤ n) : cost m n = cost m 1010 := by
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [cost,Finset.sum_range_succ,skipped m hn,add_zero]
    exact ih

private theorem arithmetic {a b c d p u v : ℕ} (ha : a = 268416) (hb : b = 253808)
    (hc : a-c = 121090) (hd : b-d = 117592) (hp : p = 8780800)
    (hu : u ≤ 1536*c) (hv : v ≤ 1536*d) :
    u+v+2*p ≤ 453082112 := by omega

theorem workload_total :
    cost 2 schedule.count + cost 3 schedule.count + 2*Canopy.preparation ≤ 453082112 := by
  rw [truncate 2 (by decide : 1010 ≤ schedule.count),truncate 3 (by decide : 1010 ≤ schedule.count)]
  exact arithmetic VortexM2.Lens.nodes.1 VortexM2.Lens.nodes.2.1 Tangent.reduced.1
    Tangent.reduced.2 Canopy.preparation_size (partial_cost 2 1010) (partial_cost 3 1010)

theorem ratio : 85*(cost 2 schedule.count + cost 3 schedule.count + 2*Canopy.preparation)
    ≤ 38515944320 :=
  (Nat.mul_le_mul_left 85 workload_total).trans (by decide)

end
end VortexM2.Graded
