import VortexM2.OrbitCaps
import VortexM2.FineWeight

open Set MeasureTheory Filter
namespace VortexM2.MomentSum
noncomputable section
open Fine (scale scale_pos)
open GlobalQ (tol tp Grid point place)
variable {a b h p s t u v x y : ℝ} {F : ℝ → ℝ} {C : ℕ → ℤ}
variable {m k w i n j : ℕ}

def read (C : ℕ → ℤ) (n : ℕ) := (C n:ℝ)/scale

def Accurate (F : ℝ → ℝ) (C : ℕ → ℤ) :=
  ∀ s ∈ Icc Tail.cut Real.pi, ∀ n, GlobalQ.Close s n →
    s*|F s-read C n| ≤ 1/2^54 ∧ s*|F s| ≤ 4096

theorem estimated (hc : Accurate F C) (hs : s ∈ Icc Tail.cut Real.pi)
    (hn : GlobalQ.Close s n) : s*|read C n| ≤ 8192 := by
  obtain ⟨he,hf⟩ := hc _ hs _ hn
  have hh := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub (read C n) (F s))
    (Orbit.range hs).1.le
  rw [abs_sub_comm (read C n),mul_sub] at hh
  linarith only [he,hf,hh,show (1:ℝ)/2^54 ≤ 1 by norm_num]

def step (w m : ℕ) : ℝ := (w:ℝ)/scale/m

theorem step_err (hg : Grid a h m k w) (hm : 0 < m) (hs : a ≤ s) :
    |h-step w m| ≤ tol*s := by
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hq := zero_lt_one.trans_le hp
  have ha := Bridge.pc.trans_le hg.start
  rw [step,← show ((m:ℝ)*h)/(m:ℝ) = h from mul_div_cancel_left₀ _ hq.ne',
    ← sub_div,abs_div,abs_of_pos hq]
  exact (div_le_self (abs_nonneg _) hp).trans (hg.width.trans (by
    linarith only [mul_pos tp ha,mul_le_mul_of_nonneg_left hs tp.le]))

theorem step_cost (hc : Accurate F C) (hs : s ∈ Icc Tail.cut Real.pi)
    (hn : GlobalQ.Close s n) (hh : h ∈ Icc (0:ℝ) s) (he : |h-p| ≤ tol*s) :
    |h*F s - p*read C n| ≤ 1/2^54 + 8192*tol := by
  have hh' := estimated hc hs hn
  have ht := (hc _ hs _ hn).1
  rw [show h*F s - p*read C n = h*(F s-read C n)+(h-p)*read C n by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hh.1]
  refine add_le_add ((mul_le_mul_of_nonneg_right hh.2 (abs_nonneg _)).trans ht)
    ((mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans ?_)
  rw [mul_assoc,mul_comm 8192]
  exact mul_le_mul_of_nonneg_left hh' tp.le

end
end VortexM2.MomentSum
