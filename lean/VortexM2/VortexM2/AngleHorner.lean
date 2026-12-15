import VortexM2.AngleTable
import VortexM2.AngleSection

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

def term (k : ℕ) : ℚ := fast k / (2*(k:ℚ)+1)

def horner (w : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | n+1, k => (term k : ℂ) + w * horner w n (k+1)

theorem expansion (w : ℂ) (n k : ℕ) : horner w n k =
    ∑ j ∈ Finset.range n, (term (k+j):ℂ)*w^j := by
  induction n generalizing k with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,ih,Finset.sum_range_succ',Finset.mul_sum]
    simp only [Nat.add_zero,pow_zero,mul_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show k+1+j=k+(j+1) by omega,pow_succ]
    ring

theorem term_eq (z : ℂ) (hk : k ≤ 48) :
    (z*((term k : ℂ)*(z^2)^k)).re =
      (coeff k:ℝ)*(z^(2*k+1)).re / (2*(k:ℝ)+1) := by
  rw [← pow_mul,show z*((term k : ℂ)*z^(2*k)) = term k*z^(2*k+1) by ring,
    ← Complex.ofReal_ratCast,Complex.re_ofReal_mul,term,fast_eq hk]
  push_cast
  ring

theorem compiled (hn : n ≤ 48) (s y : ℝ) :
    prim n s y = radial s y + (arg s y * horner ((arg s y)^2) (n+1) 0).re := by
  rw [prim,expansion,Finset.mul_sum,Complex.re_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
  rw [Nat.zero_add,term_eq _ (show k ≤ 48 by have := Finset.mem_range.mp hk; omega)]
  rfl

theorem origin (n : ℕ) (y : ℝ) : prim n 0 y = 0 := by
  have h (k : ℕ) : member k 0 y = 0 := by
    have e : arg 0 y ^ (2*k+1) = ((-y^2:ℝ):ℂ)^k * ((y:ℂ)*Complex.I) := by
      rw [arg,Complex.ofReal_zero,zero_add,pow_succ,pow_mul,mul_pow,Complex.I_sq]
      push_cast
      ring
    rw [member,e,← Complex.ofReal_pow,Complex.re_ofReal_mul]
    simp
  simp [prim,h,radial]

theorem base_compiled (hn : n ≤ 48) (s y : ℝ) :
    base n y s = radial s y + (arg s y * horner ((arg s y)^2) (n+1) 0).re := by
  rw [base,origin,sub_zero,compiled hn]

#print axioms base_compiled

end
end VortexM2.Angle
