import VortexM2.BatchLink
import VortexM2.Stage58

open Set MeasureTheory Filter
namespace VortexM2.Batch
noncomputable section
open LogFit (Block)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {k n j : ℕ} {c e ds : List ℕ}

abbrev Second (j : ℕ) := Polar.Check FastQ.c2 FastQ.edges2 j (10^14)
abbrev Third (j : ℕ) := Polar.Check FastQ.c3 FastQ.edges3 j (10^11)

structure Pending2 (n : ℕ) : Prop where
  bands : Primitive.Bands 2 initialNewtonProfile residualCap
  fixed : PlaneFit.Fixed 2 initialNewtonProfile Density.h2 residualCap PlaneFit.a2 PlaneFit.b2
  nodes : ∀ j, n ≤ j → j < 176 → j ≠ 61 → Second j

structure Pending3 (n : ℕ) : Prop where
  bands : Primitive.Bands 3 Solo.F (24/100000000000)
  fixed : PlaneFit.Fixed 3 Solo.F Density.h3 (24/100000000000) PlaneFit.a3 PlaneFit.b3
  nodes : ∀ j, n ≤ j → j < 176 → j ≠ 16 → Third j

theorem rest2 (hx : Prefix Second n) (h : Pending2 n) : Polar.Rest2 := by
  refine ⟨h.bands,h.fixed,fun j hj he => ?_⟩
  exact (lt_or_ge j n).elim (hx j) (fun hl => h.nodes j hl hj he)

theorem rest3 (hx : Prefix Third n) (h : Pending3 n) : Straight.Rest3 := by
  refine ⟨h.bands,h.fixed,fun j hj he => ?_⟩
  exact (lt_or_ge j n).elim (hx j) (fun hl => h.nodes j hl hj he)

set_option exponentiation.threshold 512 in
theorem second {j : ℕ}
    (ht : Leaf.Prefix (Leaf.accepted Leaf.Straight.poly2 Leaf.FastQ.edges2 j ds) 67)
    (hm : Polar.margin FastQ.edges2 j ds (10^14)) : Second j :=
  link Straight.poly2_eq ht hm

set_option exponentiation.threshold 512 in
theorem third {j : ℕ}
    (ht : Leaf.Prefix (Leaf.accepted Leaf.Straight.poly3 Leaf.FastQ.edges3 j ds) 67)
    (hm : Polar.margin FastQ.edges3 j ds (10^11)) : Third j :=
  link Straight.poly3_eq ht hm

end
end VortexM2.Batch
