import VortexM2.MotionVariation

open Set MeasureTheory Filter
namespace VortexM2.Motion
open Sector Low
noncomputable section
variable {m : ℕ} {r s d t y u z a b M : ℝ} {G H : ℝ → ℝ} {c : List ℚ} {x : E}

open FiniteCert

/-- Only the explicit center is tested, on the positive angular interval. -/
structure Center (m : ℕ) (c : List ℚ) (a Y : ℝ) : Prop where
  lower : ∀ d ∈ Ioc 0 Real.pi, a ≤ |diag m (graph c 0) d|
  residual : ∀ d ∈ Ioc 0 Real.pi, |traceF m (graph c 0) d| ≤ Y

theorem Center.full {Y C : ℝ} (h : Center m c a Y)
    (hm : 2 ≤ m) (hc : Small c) (ha : a ≤ 1/8)
    (hY : Y ∈ Icc 0 1) (hC : 330 ≤ C) : Estimates m c a Y C := by
  have hr (d : PhaseInterval) : |traceF m (graph c 0) d| ≤ Y := by
    rcases d.2.1.eq_or_lt with he|hd
    · simpa [traceF,den,← he] using hY.1
    exact h.residual d ⟨hd,d.2.2⟩
  refine ⟨?_,hr,variation hm hc hY.2 hC hr⟩
  intro d
  rcases d.2.1.eq_or_lt with he|hd
  · rw [Low.diag,if_pos he.symm,abs_of_pos (by positivity)]
    exact ha.trans (one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_lt_d2]))
  exact h.lower d ⟨hd,d.2.2⟩

abbrev fixed3 := Center 3 c3 (88/1000) (24/100000000000)
abbrev fixed4 := Center 4 c4 (114/1000) (5/10000000000)

theorem three_estimates (h : fixed3) : e3 :=
  h.full (by decide) c3_sum (by norm_num) (by constructor <;> norm_num) (by norm_num)

theorem four_estimates (h : fixed4) : e4 :=
  h.full (by decide) c4_sum (by norm_num) (by constructor <;> norm_num) (by norm_num)

structure Inputs3 : Prop where
  center : fixed3
  rows : Quadrature M3.mesh_ok (T3 (three_estimates center))

structure Inputs4 : Prop where
  center : fixed4
  rows : Quadrature M4.mesh_ok (T4 (four_estimates center))

theorem Inputs3.full (e : Inputs3) : Low.Inputs3 := ⟨three_estimates e.center,e.rows⟩
theorem Inputs4.full (e : Inputs4) : Low.Inputs4 := ⟨four_estimates e.center,e.rows⟩

theorem three (h : Inputs3) : ∃! x : E, Certified 3 c3 x := Low.three h.full
theorem four (h : Inputs4) : ∃! x : E, Certified 4 c4 x := Low.four h.full

#print axioms three_estimates
#print axioms four_estimates
#print axioms three
#print axioms four

end
end VortexM2.Motion
