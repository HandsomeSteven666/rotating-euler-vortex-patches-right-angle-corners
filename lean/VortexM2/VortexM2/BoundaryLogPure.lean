import VortexM2.BoundaryLogColumn

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}


open scoped ComplexConjugate

def farPair (n : ℕ) (u c : ℂ) (r : ℝ) :=
  (series n u c r+series n (conj u) c r).re

def nearPair (u c : ℂ) (r : ℝ) :=
  (piece u c r+piece (conj u) c r).re

theorem real_log (u c : ℂ) (r : ℝ) :
    (4*(u.im:ℂ)^2*c^2*Complex.log ((r:ℂ)-c)).re = 4*u.im^2*common c r := by
  rw [common,mul_assoc,show (4:ℂ)*(u.im:ℂ)^2=((4*u.im^2:ℝ):ℂ) by push_cast;rfl,
    Complex.re_ofReal_mul]

theorem pull (u c : ℂ) (r : ℝ) :
    paired u c r = nearPair u c r + 4*u.im^2*common c r := by
  rw [paired,Complex.add_re,real_log,nearPair]

theorem pull_series (n : ℕ) (u c : ℂ) (r : ℝ) :
    combined n u c r = farPair n u c r + 4*u.im^2*common c r := by
  rw [combined,Complex.add_re,real_log,farPair]

def gain (m : ℕ) (d t : ℝ) := (m:ℝ)^2*(mfoldPolarPoint m d t).im^2/d^2

def pureDensity (m n : ℕ) (F : ℝ → ℝ) (d s : ℝ) :=
  let u := mfoldPolarPoint m d (F d)
  let r := rad m (F s)
  let f := if 96*d < s then farPair n else nearPair
  ((m:ℝ)/d^2)*∑ k ∈ Finset.range m, f u (polarUnit (Orbit.angle m k s)) r

theorem isolate (hm : 1 ≤ m) (n : ℕ) (F : ℝ → ℝ) (d s : ℝ) :
    cut m n F d s = pureDensity m n F d s +
      (gain m d (F d)*Tail.rate m)*column m s (rad m (F s)) := by
  have hp : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have he : gain m d (F d)*Tail.rate m*2 = (m:ℝ)/d^2 * (4*(mfoldPolarPoint m d (F d)).im^2) := by
    have hr : (m:ℝ)^2*Tail.rate m = 2*m := by
      rw [Tail.rate,pow_two,mul_assoc,mul_div_cancel₀ _ hp,mul_comm]
    calc
      _ = (m:ℝ)^2*Tail.rate m*(mfoldPolarPoint m d (F d)).im^2/d^2*2 := by unfold gain;ring
      _ = _ := by rw [hr];ring
  rw [cut,pureDensity,column,← mul_assoc,he]
  by_cases h : 96*d < s
  · simp only [if_pos h,truncated,pull_series,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  simp only [if_neg h,balancedDensity,balance,pull,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end
end VortexM2.BoundaryLog
