import VortexM2.HolModulus

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

def term (a : ℝ) (X : ℂ) := Complex.log ((a:ℂ)^2 + X^2)

theorem term_holo (hx : wedge X) (ha : a ≠ 0) : AnalyticAt ℂ (term a) X :=
  (analyticAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl (hx.positive ha)))).comp
    (f:=fun z : ℂ => (a:ℂ)^2+z^2) (analyticAt_const.add (analyticAt_id.pow 2))

structure Fit (a : ℝ) (X : ℂ) : Prop where
  lo : Window.gap ≤ |a|
  hi : |a| ≤ 2*R
  dom : wedge X
  size : ‖X‖ ≤ 4*R

theorem Fit.ne (h : Fit a X) : a ≠ 0 := abs_pos.mp (Window.gi.trans_le h.lo)

theorem term_le (h : Fit a X) : ‖term a X‖ ≤ 100 := by
  have hl : Window.gap^2 ≤ ‖(a:ℂ)^2+X^2‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re,← Complex.ofReal_pow,Complex.ofReal_re]
    have ha := pow_le_pow_left₀ Window.gi.le h.lo 2
    rw [sq_abs] at ha
    exact ha.trans (le_add_of_nonneg_right h.dom)
  have hh : ‖(a:ℂ)^2+X^2‖ ≤ (2:ℝ)^125 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add (pow_le_pow_left₀ (abs_nonneg _) h.hi 2)
      (pow_le_pow_left₀ (norm_nonneg _) h.size 2)).trans (by norm_num [R])
  have hg := Real.log_le_log (pow_pos Window.gi 2) hl
  have hu := Real.log_le_log ((pow_pos Window.gi 2).trans_le hl) hh
  rw [Window.gap,Real.log_pow,one_div,Real.log_inv,Real.log_pow] at hg
  rw [Real.log_pow] at hu
  push_cast at hg hu
  have he : |Real.log ‖(a:ℂ)^2+X^2‖| ≤ 96 := by
    rw [abs_le]
    constructor <;> linarith only [hg,hu,Real.log_two_lt_d9]
  exact (log_bound _ he).trans (by norm_num)

end
end VortexM2.Hol
