import VortexM2.AngleBernoulli

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

def row (p : Array ℤ) (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => row p n k +
    (↑(n.factorial / (k.factorial * (n-k).factorial)) : ℤ)*p.getD k 0

def valid (p : Array ℤ) (D : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => valid p D n && decide (row p (n+1) (n+1) = if n = 0 then (D:ℤ) else 0)

variable {p : Array ℤ} {D : ℕ}

theorem row_value (p : Array ℤ) (hk : k ≤ n) :
    (row p n k : ℚ) = ∑ i ∈ Finset.range k, (n.choose i:ℚ)*(p.getD i 0 : ℚ) := by
  induction k with
  | zero => simp [row]
  | succ k ih =>
    have h : k ≤ n := by omega
    rw [row,Finset.sum_range_succ,← Nat.choose_eq_factorial_div_factorial h,
      Int.cast_add,ih h,Int.cast_mul,Int.cast_natCast]

theorem valid_ok (h : valid p D n = true) (hk : k < n) :
    (p.getD k 0:ℚ) = bernoulli k * D := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h' | rfl
    · exact ih h.1 h'
    have e : (row p (k+1) (k+1) : ℚ) =
        (∑ i ∈ Finset.range (k+1), ((k+1).choose i:ℚ)*bernoulli i) * D := by
      rw [h.2,sum_bernoulli]
      by_cases h0 : k = 0 <;> simp [h0]
    rw [row_value p le_rfl,Finset.sum_range_succ,Finset.sum_range_succ,
      add_mul,Finset.sum_mul,Nat.choose_succ_self_right] at e
    have g : (∑ i ∈ Finset.range k, ((k+1).choose i : ℚ)*(p.getD i 0:ℚ)) =
        ∑ i ∈ Finset.range k, ((k+1).choose i:ℚ)*bernoulli i*D := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [ih h.1 (Finset.mem_range.mp hi),mul_assoc]
    rw [g,add_right_inj,mul_assoc] at e
    exact mul_left_cancel₀ (by positivity) e

end
end VortexM2.Angle
