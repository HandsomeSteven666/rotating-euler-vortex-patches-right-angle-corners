import VortexM2.ScaleExpSeries

open Set
namespace VortexM2.ScaleExp
noncomputable section
open Fine (scale scale_pos)
variable {s r t x y : ℝ} {z u v : ℂ} {m k n j d : ℕ}

theorem tri (z u v : ℂ) : ‖z-v‖ ≤ ‖z-u‖ + ‖u-v‖ := by
  simpa only [dist_eq_norm] using dist_triangle z u v

def base (X : Word) := decode X / (shrink:ℂ)

def start (X : Word) : ℕ → ℕ → Word
  | 0, _ => unit
  | n+1, k => plus (mulDiv X (start X n (k+1)) (shrink*(k+1)))

theorem base_bound {X : Word} (hx : ‖decode X‖ ≤ 32) :
    ‖base X‖ ≤ 1/2^15 := by
  rw [base,norm_div,Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right hx (by positivity)).trans (by norm_num [shrink])

theorem contract (hz : ‖z‖ ≤ 1/2) (k : ℕ) :
    ‖z/((k:ℂ)+1)‖ ≤ 1/2 := by
  rw [← Nat.cast_one (R:=ℂ),← Nat.cast_add,norm_div,Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (by simp)).trans hz

theorem start_cost (X : Word) (hx : ‖base X‖ ≤ 1/2) (n k : ℕ) :
    ‖poly (base X) n k - decode (start X n k)‖ ≤ 4/scale := by
  induction n generalizing k with
  | zero => rw [poly,start,unit_eq,sub_self,norm_zero]; positivity
  | succ n ih =>
    let Y := start X n (k+1)
    have hp : 0 < shrink*(k+1) := by unfold shrink; positivity
    have he := mul_cost X Y hp
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      show decode X*decode Y / (shrink*((k:ℂ)+1)) = base X/((k:ℂ)+1) * decode Y by
        unfold base;rw [← div_div];ring] at he
    have hh := mul_le_mul (contract hx k) (ih (k+1)) (norm_nonneg _) (by norm_num)
    rw [← norm_mul,mul_sub] at hh
    rw [poly,start,plus_eq,add_sub_add_left_eq_sub]
    exact (tri _ _ _).trans ((add_le_add hh he).trans_eq (by ring))

end
end VortexM2.ScaleExp
