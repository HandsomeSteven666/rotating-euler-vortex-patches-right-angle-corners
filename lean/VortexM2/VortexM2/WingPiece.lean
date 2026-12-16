import VortexM2.WingTail

open Set MeasureTheory Filter
namespace VortexM2.Wing
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}

def polyPair (n : ℕ) (u c : ℂ) (r : ℝ) :=
  if n = 0 then 0 else farPair n u c r

theorem branch (hc : ‖c‖ = 1) (he : c.re ≤ 1/2) (hr : r ∈ Icc (0:ℝ) 1)
    (hu : ‖1-u‖ ≤ 3*d) (hv : ‖u‖ ≤ 1) (hd : d ≤ 1/16) (n : ℕ) :
    |nearPair u c r-polyPair n u c r| ≤ 112*d^2*(4*d)^n := by
  have hu' : ‖1-conj u‖ ≤ 3*d := by
    rw [← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj]
    exact hu
  have hv' : ‖conj u‖ ≤ 1 := by rwa [Complex.norm_conj]
  have hp : 0 ≤ d := by linarith only [hu,norm_nonneg (1-u)]
  unfold polyPair
  split
  · next hn =>
    rw [hn,nearPair,sub_zero,pow_zero,mul_one]
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    exact (add_le_add (omission hc he hr hu hv hd) (omission hc he hr hu' hv' hd)).trans_eq
      (by ring)
  rw [nearPair,farPair,← Complex.sub_re,add_sub_add_comm]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  refine (add_le_add (power_error hc he hr hu hv hd n)
    (power_error hc he hr hu' hv' hd n)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg d]) (by positivity)

def part (n k : ℕ) (u c : ℂ) (r : ℝ) :=
  if k = 0 then nearPair u c r else polyPair n u c r

theorem part_error (hm : m ∈ Icc 2 3) (hs : s ∈ Ioc 0 Real.pi) (hr : r ∈ Icc (0:ℝ) 1)
    (hu : ‖1-u‖ ≤ 3*d) (hv : ‖u‖ ≤ 1) (hd : d ≤ 1/16) (n : ℕ) (hk : k < m) :
    let c := polarUnit (Orbit.angle m k s)
    |nearPair u c r-part n k u c r| ≤ 112*d^2*(4*d)^n := by
  have hp : 0 ≤ d := by linarith only [hu,norm_nonneg (1-u)]
  intro c
  unfold part
  split
  · rw [sub_self,abs_zero];positivity
  · next hn =>
    exact branch (polarUnit_norm _) (other hm hk hn hs) hr hu hv hd n

end
end VortexM2.Wing
