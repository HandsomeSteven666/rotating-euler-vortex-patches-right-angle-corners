import VortexM2.OrbitProduct

open Set MeasureTheory Filter
namespace VortexM2.Orbit
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m k n j : ℕ}

theorem rim_bound (hs : s ∈ Ioc 0 Real.pi) (ha : s^2/162 ≤ 1-a)
    (hx : x ∈ Icc (0:ℝ) 1) :
    s*|(1-x^2)/gap a x| ≤ 26 := by
  have ht := hs.1
  have hz := gap_floor ha hs hx.1
  have hp := lt_of_lt_of_le (by positivity : 0 < s^2/162) hz
  have hu : (1-x)^2 ≤ gap a x := le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) hx.1)
      ((div_nonneg (sq_nonneg _) (by norm_num)).trans ha))
  have he : 1-x^2 ≤ 2*(1-x) := by linarith only [sq_nonneg (1-x)]
  rw [abs_div,abs_of_pos hp,abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2)),
    ← mul_div_assoc,div_le_iff₀ hp]
  linarith only [hz,hu,hp,sq_nonneg (s-13*(1-x)),mul_le_mul_of_nonneg_left he ht.le]

theorem rim_quot (hs : s ∈ Ioc 0 Real.pi) (ha : s^2/162 ≤ 1-a)
    (hx : x ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (hb : |b| ≤ 1)
    (he : |x-u| ≤ 3*noise s) (hf : |a-b| ≤ noise s) :
    s*|(1-x^2)/gap a x - (1-u^2)/gap b u| ≤ 524288*eps := by
  apply quot_cost hs (gap_floor ha hs hx.1) (rim_bound hs ha hx) _ (gap_cost hx hu hb he hf)
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact (square (unit_abs hx) (unit_abs hu) he).trans (by linarith only [nn s])

def rimEval (m : ℕ) (a r : ℝ) :=
  r^2 * (1+(1-(r^m)^2)/gap a (r^m)) - 1

theorem rim_cost (hs : s ∈ Ioc 0 Real.pi) (hm : m ≤ 3)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hb : |b| ≤ 1)
    (he : |r-t| ≤ noise s) (hf : |Real.cos s-b| ≤ noise s) :
    s*|rim m s r-rimEval m b t| ≤ 525248*eps := by
  have ha := separated hs.1 (show s/3 ≤ min s (2*Real.pi-s) from
    le_min (by linarith only [hs.1]) (by linarith only [hs.1,hs.2]))
  have hx : r^m ∈ Icc (0:ℝ) 1 := ⟨pow_nonneg hr.1 _,pow_le_one₀ hr.1 hr.2⟩
  have hu : t^m ∈ Icc (0:ℝ) 1 := ⟨pow_nonneg ht.1 _,pow_le_one₀ ht.1 ht.2⟩
  have hc := rim_quot hs ha hx hu hb (powers hm hr ht he) hf
  have hd := square (unit_abs hr) (unit_abs ht) he
  have hv : |t^2| ≤ 1 := unit_abs ⟨pow_nonneg ht.1 _,pow_le_one₀ ht.1 ht.2⟩
  have hl : s * |1+(1-(r^m)^2)/gap (Real.cos s) (r^m)| ≤ 30 := by
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hs.1.le).trans ?_
    rw [abs_one,mul_add,mul_one]
    linarith only [rim_bound hs ha hx,hs.2,Real.pi_lt_four]
  rw [rim,rimEval,sub_sub_sub_cancel_right,mul_comm (r^2),mul_comm (t^2),← abs_of_pos hs.1,
    ← abs_mul,abs_of_pos hs.1,mul_sub,← mul_assoc,← mul_assoc s]
  have hl' := hl
  rw [← abs_of_pos hs.1,← abs_mul,abs_of_pos hs.1] at hl'
  have hv' := product (v:=t^2) (y:=r^2)
    (u:=s*(1+(1-(t^m)^2)/gap b (t^m))) hl' hv (by
      rw [← mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_of_pos hs.1]
      exact hc : |_ - _| ≤ 524288*eps) hd
  exact hv'.trans (by linarith only [small hs])

end
end VortexM2.Orbit
