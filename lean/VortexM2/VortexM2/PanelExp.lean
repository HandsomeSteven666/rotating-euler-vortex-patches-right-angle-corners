import VortexM2.RatIntervalGrid

namespace VortexM2.Panels
noncomputable section
variable {x : ℝ}
/-- Enclose a positive exponential by range reduction, then iterate in
fixed-point natural numbers. Only the two conversions use rational arithmetic. -/
def base : ℕ := 2^124
def depth : ℕ := 56
def square : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k+1, a, e => square k (a*a/base+e) e

def seed (z : ℚ) := ⌊z*base⌋₊
def N : ℚ := 2^depth
def lo (z : ℚ) : ℚ := (square depth (seed (1+z/N)) 0 : ℚ)/base
def hi (z : ℚ) : ℚ := (square depth (seed (1/(1-z/N))+1) 1 : ℚ)/base

theorem bp : 0 < (base:ℝ) := by unfold base; positivity

theorem between (a : ℕ) :
    ((a/base : ℕ):ℝ) ≤ (a:ℝ)/base ∧ (a:ℝ)/base ≤ ((a/base+1 : ℕ):ℝ) := by
  have h : 0 < base := by unfold base; positivity
  rw [le_div_iff₀ bp,div_le_iff₀ bp]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self a base,by
    exact_mod_cast (Nat.lt_mul_div_succ a h).le.trans_eq (Nat.mul_comm _ _)⟩

theorem round (k a : ℕ) (hx : 0 ≤ x) :
    ((a:ℝ) ≤ x*base → (square k a 0:ℝ) ≤ x^(2^k:ℕ)*base) ∧
    (x*base ≤ (a:ℝ) → x^(2^k:ℕ)*base ≤ (square k a 1:ℝ)) := by
  induction k generalizing x a with
  | zero => simp [square]
  | succ k ih =>
    rw [pow_succ',pow_mul]
    have h := between (a*a)
    rw [Nat.cast_mul] at h
    simp only [square,Nat.add_zero]
    constructor
    · intro h0
      apply (ih _ (sq_nonneg x)).1
      refine h.1.trans ?_
      rw [div_le_iff₀ bp,show x^2*base*base=x*base*(x*base) by ring]
      exact mul_self_le_mul_self (by positivity) h0
    intro h0
    apply (ih _ (sq_nonneg x)).2
    refine le_trans ?_ h.2
    rw [le_div_iff₀ bp,show x^2*base*base=x*base*(x*base) by ring]
    exact mul_self_le_mul_self (by positivity) h0

theorem seeds {z : ℚ} (hz : 0 ≤ z) : (seed z:ℝ) ≤ (z:ℝ)*base ∧
    (z:ℝ)*base ≤ ((seed z+1:ℕ):ℝ) := by
  unfold seed
  exact ⟨by exact_mod_cast Nat.floor_le (show 0 ≤ z*(base:ℚ) by positivity),
    by exact_mod_cast (Nat.lt_floor_add_one (z*base)).le⟩

theorem sound {z : ℚ} (hz : 0 ≤ z) (hu : z < N) :
    (lo z:ℝ) ≤ Real.exp z ∧ Real.exp z ≤ (hi z:ℝ) := by
  have hn : 0 < N := by unfold N; positivity
  have hy : 0 < 1-z/N := sub_pos.mpr ((div_lt_one hn).mpr hu)
  let x := (z:ℝ)/(N:ℝ)
  have he : Real.exp (z:ℝ) = (Real.exp x)^(2^depth:ℕ) := by
    rw [← Real.exp_nat_mul]
    unfold x N
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
  have h1 := (seeds (show 0 ≤ 1+z/N by positivity)).1
  have h2 := (seeds (show 0 ≤ 1/(1-z/N) by positivity)).2
  have hl : ((1+z/N:ℚ):ℝ) ≤ Real.exp x := by push_cast; unfold x; linarith [Real.add_one_le_exp ((z:ℝ)/N)]
  have hh : Real.exp x ≤ ((1/(1-z/N):ℚ):ℝ) := by
    push_cast
    have hpos : 0 < 1-x := by unfold x; exact_mod_cast hy
    have h : 1-x ≤ (Real.exp x)⁻¹ := by rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)]
    rw [one_div]
    exact (le_inv_comm₀ (Real.exp_pos x) hpos).mpr h
  rw [he,lo,hi,Rat.cast_div,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,
    Rat.cast_natCast,div_le_iff₀ bp,le_div_iff₀ bp]
  exact ⟨(round _ _ (Real.exp_pos x).le).1 (h1.trans (mul_le_mul_of_nonneg_right hl bp.le)),
    (round _ _ (Real.exp_pos x).le).2 ((mul_le_mul_of_nonneg_right hh bp.le).trans h2)⟩

example : lo (1/2) ≥ 1648/1000 ∧ hi (1/2) ≤ 1649/1000 := by decide +kernel
#print axioms sound

end
end VortexM2.Panels
