import VortexM2.PrismEngine
import VortexM2.RidgeScore

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Ridge (prec Box Frame Enclosed pp)
local notation "R" => (prec:ℝ)
variable {D S : Box} {i j l h : ℕ} {c q : ℝ}

theorem near_le (ha : x ∈ Icc (i:ℝ) j) (hb : y ∈ Icc (l:ℝ) h) :
    (near i j l h:ℝ) ≤ |x-y| := by
  rw [near,Nat.cast_max]
  refine max_le ?_ ?_
  · rcases le_total h i with he|he
    · rw [Nat.cast_sub he]
      exact (sub_le_sub ha.1 hb.2).trans (le_abs_self _)
    rw [Nat.sub_eq_zero_of_le he,Nat.cast_zero]
    exact abs_nonneg _
  rcases le_total j l with he|he
  · rw [Nat.cast_sub he,abs_sub_comm]
    exact (sub_le_sub hb.1 ha.2).trans (le_abs_self _)
  rw [Nat.sub_eq_zero_of_le he,Nat.cast_zero]
  exact abs_nonneg _

theorem far_ge (ha : x ∈ Icc (i:ℝ) j) (hb : y ∈ Icc (l:ℝ) h) :
    |x-y| ≤ (far i j l h:ℝ) := by
  rw [far,Nat.cast_max,abs_le]
  constructor
  · rw [neg_le,neg_sub]
    exact (sub_le_sub hb.2 ha.1).trans ((Ridge.le_trunc _ _).trans (le_max_right _ _))
  exact (sub_le_sub ha.2 hb.1).trans ((Ridge.le_trunc _ _).trans (le_max_left _ _))

theorem floor_div (n : ℕ) (hp : 0 < k) : ((n/k:ℕ):ℝ) ≤ (n:ℝ)/k := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self n k

theorem ceil_div (n : ℕ) (hp : 0 < k) : (n:ℝ)/k ≤ (↑(1+n/k):ℝ) := by
  simpa only [Nat.cast_one,mul_one,Nat.cast_add] using
    Ridge.round_up n 1 (q:=k) (by positivity)

def vertical (a b : ℝ) := (R*(a-b))^2/(2*a*b)

theorem climb (h : Frame D c a) (g : Frame S q b) (ha : 0 < D.a) (hb : 0 < S.a) :
    vertical a b ∈ Icc (valley D S:ℝ) (peak D S) := by
  have hh : 0 < D.b := by exact_mod_cast h.pos.trans_le h.expo.2
  have hg : 0 < S.b := by exact_mod_cast g.pos.trans_le g.expo.2
  rw [vertical,mul_pow,← sq_abs (a-b),valley,peak]
  constructor
  · refine (floor_div _ (by positivity)).trans ?_
    push_cast
    rw [mul_pow]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (near_le h.expo g.expo) 2) (sq_nonneg _))
      (mul_pos (mul_pos two_pos h.pos) g.pos)
      (mul_le_mul (mul_le_mul_of_nonneg_left h.expo.2 two_pos.le) g.expo.2 g.pos.le (by positivity))
  refine le_trans ?_ (ceil_div _ (by positivity))
  push_cast
  rw [mul_pow]
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (far_ge h.expo g.expo) 2) (sq_nonneg _))
    (by positivity)
    (mul_le_mul (mul_le_mul_of_nonneg_left h.expo.1 two_pos.le) g.expo.1
      (by positivity) (mul_nonneg two_pos.le h.pos.le))

end
end VortexM2.Prism
