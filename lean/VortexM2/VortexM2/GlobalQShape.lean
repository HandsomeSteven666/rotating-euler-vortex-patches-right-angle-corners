import VortexM2.GlobalQFactor

open Set MeasureTheory Filter
namespace VortexM2.GlobalQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Fine (scale scale_pos)
variable {k n j : ℕ} {A L : Poly} {c : List ℕ}

def slope (A : Poly) (n : ℕ) := factor n * evaluate A (index n)

theorem center_values (hs : s ∈ Ioc 0 Real.pi) (hn : Close s n) :
    |mellinQ Bridge.P2 (centerZ s) - evaluate Density.a2 (index n)| ≤ 1/2^197 ∧
    |mellinQ Bridge.P3 (centerZ s) - evaluate Density.a3 (index n)| ≤ 1/2^197 :=
  pair (index_le n) (Bridge.zmem hs) (z_error hs hn)

theorem graph {P : ℝ → ℝ} (hg : Bridge.Frame P F y) (hs : s ∈ Ioc 0 Real.pi)
    (hn : Close s n)
    (he : |mellinQ P (centerZ s) - evaluate A (index n)| ≤ 1/2^197) :
    |F s - (n:ℝ)/scale * slope A n| ≤ s*(1/2^195) := by
  let q := mellinQ P (centerZ s)
  have hq : |q| ≤ 4 := hg.q (Bridge.zmem hs)
  have hm := factor_mem n
  have hr : |Bridge.fac s*q - slope A n| ≤ 1/2^196 := by
    rw [show Bridge.fac s*q - slope A n =
      (Bridge.fac s-factor n)*q + factor n*(q-evaluate A (index n)) by unfold slope; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hm.1]
    exact (add_le_add (mul_le_mul (factor_error hs hn) hq (abs_nonneg _) (mul_pos two_pos tp).le)
      (mul_le_mul hm.2 he (abs_nonneg _) zero_le_one)).trans (by norm_num [tol])
  have hl : |slope A n| ≤ 5 := by
    have hc := Bridge.fac_bounds hs
    have hh : |Bridge.fac s*q| ≤ 4 := by
      rw [abs_mul,abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hc.1)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans hq
    linarith only [(abs_sub_abs_le_abs_sub (slope A n) (Bridge.fac s*q)),
      abs_sub_comm (slope A n) (Bridge.fac s*q),hr,hh,show (1:ℝ)/2^196 ≤ 1 by norm_num]
  rw [hg.graph s hs,centerA,mul_assoc]
  change |s*(Bridge.fac s*q) - _| ≤ _
  rw [show s*(Bridge.fac s*q) - (n:ℝ)/scale * slope A n =
    s*(Bridge.fac s*q-slope A n) - ((n:ℝ)/scale-s)*slope A n by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hs.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hr hs.1.le)
    (mul_le_mul hn hl (abs_nonneg _) (mul_pos tp hs.1).le)).trans (by
      rw [mul_comm tol, mul_assoc s tol,← mul_add]
      exact mul_le_mul_of_nonneg_left (by norm_num [tol]) hs.1.le)

end
end VortexM2.GlobalQ
