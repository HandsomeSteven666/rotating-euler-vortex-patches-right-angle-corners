import VortexM2.OrbitQuotient

open Set MeasureTheory Filter
namespace VortexM2.Orbit
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m k n j : ℕ}

theorem nn (s : ℝ) : 0 ≤ noise s := mul_nonneg ep.le (sq_nonneg _)

theorem product {q h l : ℝ} (hx : |x| ≤ p) (hv : |v| ≤ q)
    (hu : |x-u| ≤ h) (hy : |y-v| ≤ l) :
    |x*y-u*v| ≤ p*l+h*q := by
  have hp := (abs_nonneg _).trans hx
  have hh := (abs_nonneg _).trans hu
  rw [show x*y-u*v = x*(y-v)+(x-u)*v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hx hy (abs_nonneg _) hp)
    (mul_le_mul hu hv (abs_nonneg _) hh)

theorem square (hx : |x| ≤ 1) (hu : |u| ≤ 1) (he : |x-u| ≤ p) :
    |x^2-u^2| ≤ 2*p := by
  rw [pow_two,pow_two]
  exact (product hx hu he he).trans_eq (by ring)

theorem unit_abs (hx : x ∈ Icc (0:ℝ) 1) : |x| ≤ 1 :=
  (abs_of_nonneg hx.1).trans_le hx.2

theorem angle_abs (hx : |x| ≤ 1) : |1-x| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add le_rfl hx).trans (by norm_num))

theorem powers (hm : m ≤ 3) (hx : x ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (he : |x-u| ≤ noise s) : |x^m-u^m| ≤ 3*noise s := by
  have h : ∀ k : ℕ, |x^k-u^k| ≤ k*noise s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have ht : |x^k| ≤ 1 := unit_abs ⟨pow_nonneg hx.1 _,pow_le_one₀ hx.1 hx.2⟩
      rw [pow_succ,pow_succ,Nat.cast_succ]
      exact (product ht (unit_abs hu) ih he).trans_eq (by ring)
  exact (h m).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (nn s))

theorem gap_cost (hx : x ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hb : |b| ≤ 1) (he : |x-u| ≤ 3*noise s) (hf : |a-b| ≤ noise s) :
    |gap a x-gap b u| ≤ 32*noise s := by
  have hx' : 1-x ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  have hu' : 1-u ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
  have hr := square (unit_abs hx') (unit_abs hu') (by
    rw [sub_sub_sub_cancel_left,abs_sub_comm];exact he : |1-x-(1-u)| ≤ 3*noise s)
  have hp := product (unit_abs hx) (angle_abs hb) he (by
    rw [sub_sub_sub_cancel_left,abs_sub_comm];exact hf : |1-a-(1-b)| ≤ noise s)
  rw [gap,gap,add_sub_add_comm,mul_assoc 2,mul_assoc 2,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hr,hp,nn s]

end
end VortexM2.Orbit
