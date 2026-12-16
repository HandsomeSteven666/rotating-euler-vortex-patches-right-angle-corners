import VortexM2.BoundaryLogGrid

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

structure Grids (d : ℝ) where
  first : Grid (pad d) (low d)
  second : Grid (high d) (top d)

def Grids.eval (p : Grids d) (G : ℝ → ℝ) := p.first.eval G + p.second.eval G

theorem interval_cost {l r f g : ℝ} (hd : d ∈ Ioc 0 Real.pi) (he : 0 ≤ e)
    (ha : |l-f| ≤ (low d-pad d)*e) (hb : |r-g| ≤ (top d-high d)*e) :
    |(l+r)-(f+g)| ≤ 96*d*e := by
  rw [add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add ha hb).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ he
  have ht := trim hd
  have hh : top d ≤ 96*d := min_le_left _ _
  linarith only [hh,ht.first,ht.left,ht.right]

theorem Grids.rounding {J : ℂ → ℂ} (p : Grids d) (hj : LogApprox J)
    (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y)
    (hd : d ∈ Ioc 0 Real.pi) (he : 1/2^300 ≤ d/2^100) :
    |p.eval (evalDensity J m F d)-p.eval (shortDensity m F d)| ≤ logCost := by
  refine le_trans ?_ (eval_cost he)
  have hu := unit_pos
  exact interval_cost hd (by positivity)
    (p.first.change fun _ _ hs => evalDensity_error hj hm hf hd he (before hd hs))
    (p.second.change fun h _ hs => evalDensity_error hj hm hf hd he (after hd h hs))

def Grids.LocalBound (p : Grids d) (G : ℝ → ℝ) (e : ℝ) :=
  p.first.LocalBound G e ∧ p.second.LocalBound G e

theorem Grids.integrate (p : Grids d) (hm : 2 ≤ m) (hf : Bridge.Frame P F y)
    (hd : d ∈ Ioc 0 Real.pi) (he : 0 ≤ e) (h : p.LocalBound (shortDensity m F d) e) :
    |trimmed m F d - p.eval (shortDensity m F d)| ≤ 96*d*e := by
  have ht := trim hd
  have hl := ht.left.le.trans (ht.right.trans ht.inside)
  exact interval_cost hd he
    (p.first.integrate (fun _ _ ha hb hc => short_i hm hf hd
      (ht.first.le.trans ha) hb (hc.trans hl)) h.1)
    (p.second.integrate (fun _ _ ha hb hc => short_i hm hf hd
      (hd.1.le.trans (ht.right.trans ha)) hb hc) h.2)

end
end VortexM2.BoundaryLog
