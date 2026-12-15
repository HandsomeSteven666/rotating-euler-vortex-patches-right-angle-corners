import VortexM2.FarQuadDelta

open Set MeasureTheory Filter
namespace VortexM2.FarQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

def rem (X : ℂ) := Complex.log (1+X)-X

theorem rem_holo (hx : ‖X‖ ≤ 3/4) : AnalyticAt ℂ rem X := by
  have hh : 1+X ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.add_re,Complex.one_re]
    linarith only [hx,(abs_le.mp (Complex.abs_re_le_norm X)).1]
  exact ((analyticAt_clog hh).comp (f:=fun z : ℂ => 1+z)
    (analyticAt_const.add analyticAt_id)).sub analyticAt_id

theorem rem_le (hx : ‖X‖ ≤ 3/4) : ‖rem X‖ ≤ 2*‖X‖^2 := by
  have hp : 1/4 ≤ 1-‖X‖ := by linarith only [hx]
  have he := one_div_le_one_div_of_le (by norm_num) hp
  rw [one_div] at he
  norm_num at he
  unfold rem
  refine (Complex.norm_log_one_add_sub_self_le (by linarith only [hx] : ‖X‖ < 1)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg ‖X‖)]

theorem rem_delta (w : Input P Y D) (hv : ‖V‖ ≤ 2) :
    ‖rem (delta P Y D V)‖ ≤ 50*‖D‖^2 := by
  refine (rem_le (w.small hv)).trans ?_
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (w.delta_le hv) 2]

def core (P Y D : ℂ) := -rem (delta P Y D (-2)) - rem (delta P Y D 2) - 2*D^2*beta P Y

theorem core_le (w : Input P Y D) : ‖core P Y D‖ ≤ 106*‖D‖^2 := by
  unfold core
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_neg,norm_mul,norm_mul,norm_pow,Complex.norm_ofNat]
  linarith only [rem_delta w (V:=2) (by norm_num),rem_delta w (V:= -2) (by norm_num),
    mul_le_mul_of_nonneg_left w.beta_le (sq_nonneg ‖D‖)]

end
end VortexM2.FarQuad
