import VortexM2.OrbitMain

open Set MeasureTheory Filter
namespace VortexM2.Orbit
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m k n j : ℕ}

open Primitive (rad)

def approximation (m : ℕ) (X Y : ℕ → ℝ) (t : ℝ) :=
  ∑ k ∈ Finset.range m, main (X k) (Y k) t

structure Values (m : ℕ) (F : ℝ → ℝ) (s c t : ℝ) (X Y : ℕ → ℝ) : Prop where
  site : s ∈ Icc Tail.cut Real.pi
  order : 2 ≤ m ∧ m ≤ 3
  nonneg : 0 ≤ F s
  interval : t ∈ Icc (0:ℝ) 1
  radial : |rad m (F s) - t| ≤ noise s
  phase : |c| ≤ 1 ∧ |Real.cos s-c| ≤ noise s
  roots : ∀ k < m, |X k| ≤ 1 ∧ |Y k| ≤ 1 ∧
    |Real.cos (angle m k s) - X k| ≤ noise s ∧
    |Real.sin (angle m k s) - Y k| ≤ noise s

namespace Values
variable {X Y : ℕ → ℝ} {c : ℝ} (h : Values m F s c t X Y)
include h

theorem interval_exact : rad m (F s) ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (div_nonneg h.nonneg (Nat.cast_nonneg _)))⟩

theorem ray (hk : k < m) :
    Ray s (Real.cos (angle m k s)) (Real.sin (angle m k s)) (rad m (F s)) (X k) (Y k) t := by
  obtain ⟨hu,hv,h₁,h₂⟩ := h.roots k hk
  have hs := range h.site
  have hl := arc_range (Nat.le_trans (by decide) h.order.1) h.order.2 hk hs
  exact ⟨h.site,Real.cos_sq_add_sin_sq _,separated hs.1 hl,h.interval_exact,h.interval,
    hu,hv,h₁,h₂,h.radial⟩

theorem area_cost : s*|Moments.area m F s - approximation m X Y t| ≤ 1/2^55 := by
  rw [area_eq h.order.1 (range h.site),bulk,approximation,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (range h.site).1.le).trans ?_
  rw [Finset.mul_sum]
  have he := Finset.sum_le_sum (s:=Finset.range m) fun k hk =>
    (h.ray (Finset.mem_range.mp hk)).main_cost
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  have hm : (m:ℝ) ≤ 3 := by exact_mod_cast h.order.2
  exact he.trans ((mul_le_mul_of_nonneg_right hm (mul_nonneg (by norm_num) ep.le)).trans
    (by norm_num [eps]))

theorem edge_cost : s*|Moments.edge m F s - rimEval m c t| ≤ 1/2^55 := by
  rw [edge (Nat.le_trans (by decide) h.order.1)]
  exact (rim_cost (range h.site) h.order.2 h.interval_exact h.interval
    h.phase.1 h.radial h.phase.2).trans (by norm_num [eps])

end Values

end
end VortexM2.Orbit
