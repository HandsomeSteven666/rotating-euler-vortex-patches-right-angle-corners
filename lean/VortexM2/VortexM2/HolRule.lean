import VortexM2.HolColumn

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

open RootGrid
variable {n j : ℕ} {G : ℝ → ℝ → ℝ}

theorem interior (hj : j < n) : node n j ∈ Ioc (-1:ℝ) 1 := by
  have h : (j:ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hp : 0 < (n:ℝ) := by linarith only [h,Nat.cast_nonneg (α:=ℝ) j]
  have ht : theta n j < Real.pi := by
    rw [theta,div_lt_iff₀ (by positivity),mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right (by linarith only [h]) Real.pi_pos
  refine ⟨?_,(node_mem n j).2⟩
  rw [node,← Real.cos_pi]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by unfold theta;positivity) le_rfl ht

theorem param_mem (hx : x ∈ Ioc (-1:ℝ) 1) : param x ∈ Flat.chart := by
  rw [param]
  constructor <;> linarith only [hx.1,hx.2]

def basis (n j : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range n, ((if k = 0 then (1:ℝ) else 2)/(n:ℝ)) *
    chebEval k (node n j) * chebEval k x

theorem weights (n : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    interp n F x = ∑ j ∈ Finset.range n, basis n j x * F (node n j) := by
  unfold basis interp RootGrid.coeff
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem exchange (h : ∀ y ∈ Ioc (-1:ℝ) 1, IntervalIntegrable (G y) volume a b)
    (n : ℕ) (x : ℝ) :
    IntervalIntegrable (fun u => interp n (fun y => G y u) x) volume a b ∧
    (∫ u in a..b, interp n (fun y => G y u) x) =
      interp n (fun y => ∫ u in a..b, G y u) x := by
  let v := fun j u => basis n j x * G (node n j) u
  have hv (j) (hj : j ∈ Finset.range n) : IntervalIntegrable (v j) volume a b :=
    (h _ (interior (Finset.mem_range.mp hj))).const_mul _
  simp only [weights]
  constructor
  · have he : (∑ j ∈ Finset.range n, v j) = fun u => ∑ j ∈ Finset.range n, v j u := by
      ext u
      rw [Finset.sum_apply]
    have hi := IntervalIntegrable.sum (Finset.range n) (f:=v) hv
    rw [he] at hi
    exact hi
  change (∫ u in a..b, ∑ j ∈ Finset.range n, v j u) = _
  rw [intervalIntegral.integral_finset_sum (f:=v) hv]
  simp only [v,intervalIntegral.integral_const_mul]

end
end VortexM2.Hol
