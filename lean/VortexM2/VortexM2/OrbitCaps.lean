import VortexM2.OrbitNodes

open Set MeasureTheory Filter
namespace VortexM2.Orbit
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m k n j : ℕ}

open Primitive (rad)

namespace Values
variable {X Y : ℕ → ℝ} {c : ℝ} (h : Values m F s c t X Y)
include h

theorem area_cap : |Moments.area m F s| ≤ 840 := by
  rw [area_eq h.order.1 (range h.site),bulk]
  have he := Finset.sum_le_sum (s:=Finset.range m) fun k hk =>
    (h.ray (Finset.mem_range.mp hk)).main_bound
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  have hm : (m:ℝ) ≤ 3 := by exact_mod_cast h.order.2
  exact (Finset.abs_sum_le_sum_abs _ _).trans (he.trans (by linarith only [hm]))

theorem edge_cap : s*|Moments.edge m F s| ≤ 34 := by
  have hs := range h.site
  have hr := h.interval_exact
  have ha := separated hs.1 (show s/3 ≤ min s (2*Real.pi-s) from
    le_min (by linarith only [hs.1]) (by linarith only [hs.1,hs.2]))
  have hx : (rad m (F s))^m ∈ Icc (0:ℝ) 1 := ⟨pow_nonneg hr.1 _,pow_le_one₀ hr.1 hr.2⟩
  have hu := rim_bound hs ha hx
  have hv : |rad m (F s)^2| ≤ 1 := unit_abs ⟨pow_nonneg hr.1 _,pow_le_one₀ hr.1 hr.2⟩
  rw [edge (Nat.le_trans (by decide) h.order.1),rim]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hs.1.le).trans ?_
  rw [abs_mul,abs_one]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    ((mul_le_of_le_one_left (abs_nonneg _) hv).trans (abs_add_le _ _)) le_rfl) hs.1.le).trans ?_
  rw [abs_one,mul_add,mul_add,mul_one]
  linarith only [hu,hs.2,Real.pi_lt_four]

theorem estimates :
    (s*|Moments.area m F s - approximation m X Y t| ≤ 1/2^55 ∧
      s*|Moments.area m F s| ≤ 4096) ∧
    (s*|Moments.edge m F s - rimEval m c t| ≤ 1/2^55 ∧ s*|Moments.edge m F s| ≤ 4096) :=
  ⟨⟨h.area_cost,(mul_le_mul (h.site.2.trans Real.pi_lt_four.le) h.area_cap (abs_nonneg _)
    (by norm_num)).trans (by norm_num)⟩,h.edge_cost,h.edge_cap.trans (by norm_num)⟩

end Values

end
end VortexM2.Orbit
