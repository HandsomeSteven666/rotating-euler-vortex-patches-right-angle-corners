import VortexM2.HolCorrection

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

open RootGrid
variable {n : ℕ}

def factor (n k : ℕ) (x : ℝ) :=
  (if k = 0 then (1:ℝ) else 2)/(n:ℝ) * chebEval k x

theorem energy (n : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range n, (basis n j x)^2 =
    ∑ k ∈ Finset.range n, factor n k x * chebEval k x := by
  have he (j : ℕ) : basis n j x ^ 2 =
      ∑ k ∈ Finset.range n, factor n k x * (basis n j x * chebEval k (node n j)) := by
    rw [sq]
    conv => lhs;rhs;unfold basis
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [factor]
    ring
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.mul_sum,← weights n (chebEval k) x,exact_low (Finset.mem_range.mp hk)]

theorem energy_bound (hn : 0 < n) (hx : x ∈ Icc (-1:ℝ) 1) :
    ∑ j ∈ Finset.range n, (basis n j x)^2 ≤ 2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [energy]
  calc
    _ ≤ ∑ _k ∈ Finset.range n, (2:ℝ)/n := by
      refine Finset.sum_le_sum fun k _ => ?_
      have he := pow_le_pow_left₀ (abs_nonneg _) (chebEval_abs_le_one k hx.1 hx.2) 2
      rw [sq_abs,one_pow] at he
      rw [factor,mul_assoc,← sq]
      refine (mul_le_of_le_one_right ?_ he).trans (div_le_div_of_nonneg_right ?_ hp.le)
      · split <;> positivity
      · split <;> norm_num
    _ = 2 := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']

theorem interpolation_bound (hn : 0 < n) (hx : x ∈ Icc (-1:ℝ) 1)
    (h : ∀ j < n, |F (node n j)| ≤ b) :
    |interp n F x|^2 ≤ 2*((n:ℝ)*b^2) := by
  have he : ∑ j ∈ Finset.range n, (F (node n j))^2 ≤ (n:ℝ)*b^2 := by
    have hh := Finset.sum_le_sum (s:=Finset.range n) fun j hj =>
      pow_le_pow_left₀ (abs_nonneg _) (h j (Finset.mem_range.mp hj)) 2
    simpa only [sq_abs,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hh
  rw [sq_abs,weights]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => basis n j x) (fun j => F (node n j))).trans
    (mul_le_mul (energy_bound hn hx) he (Finset.sum_nonneg fun _ _ => sq_nonneg _) two_pos.le)

end
end VortexM2.Hol
