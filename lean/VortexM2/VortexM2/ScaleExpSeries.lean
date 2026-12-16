import VortexM2.ScaleExpCode

open Set
namespace VortexM2.ScaleExp
noncomputable section
open Fine (scale scale_pos)
variable {s r t x y : ℝ} {z u v : ℂ} {m k n j d : ℕ}

def poly (z : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 1
  | n+1, k => 1 + z/((k:ℂ)+1) * poly z n (k+1)

def shrink : ℕ := 2^20

theorem poly_sum (z : ℂ) (n k : ℕ) : poly z n k =
    ∑ j ∈ Finset.range (n+1), z^j * k.factorial / (k+j).factorial := by
  induction n generalizing k with
  | zero =>
    have hp : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    simp [poly,hp]
  | succ n ih =>
    have hp : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have ht : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    rw [poly,Finset.sum_range_succ',ih,Finset.mul_sum,add_comm 1]
    simp only [Nat.add_zero,pow_zero,one_mul,div_self hp]
    refine congrArg (· + (1:ℂ)) (Finset.sum_congr rfl fun j _ => ?_)
    rw [Nat.factorial_succ k,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      show k+(j+1) = k+1+j by omega,pow_succ]
    have hh : (((k+1+j).factorial:ℕ):ℂ) ≠ 0 :=
      by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
    ring

theorem poly_cost (hz : ‖z‖ ≤ 1/2^15) :
    ‖Complex.exp z - poly z 19 0‖ ≤ 1/2^300 := by
  have he := Complex.exp_bound (hz.trans (by norm_num)) (by decide : 0 < 20)
  rw [poly_sum]
  simp only [Nat.factorial_zero,Nat.cast_one,mul_one,Nat.zero_add]
  exact he.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz 20)
    (by positivity)).trans (by norm_num [Nat.factorial]))

end
end VortexM2.ScaleExp
