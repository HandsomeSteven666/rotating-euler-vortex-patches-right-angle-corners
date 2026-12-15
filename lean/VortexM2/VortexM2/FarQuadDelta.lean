import VortexM2.FarQuadProfile

open Set MeasureTheory Filter
namespace VortexM2.FarQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

structure Input (P Y D : ℂ) : Prop where
  target : ‖P‖ ≤ 21/20
  tip : ‖Y‖ ≤ 21/20
  angle : Hol.wedge Y
  step : ‖D‖ ≤ 1/7

theorem close (h : ‖Q-1‖ ≤ 1/40) : ‖Q‖ ≤ 21/20 := by
  have he := norm_add_le (Q-1) 1
  rw [sub_add_cancel,norm_one] at he
  linarith only [h,he]

theorem input (ha : Disk.audit A = true) (hz : Disk.parameter Z)
    (hh : Band h) (ht : circle T) (hξ : ξ ∈ Icc (0:ℝ) 1) :
    Input (Disk.q A Z) ((ξ:ℂ)*source A Z h T) ((h:ℂ)*T)⁻¹ := by
  have hq := source_close ha hz hh ht
  refine ⟨close (Disk.q_error ha (Disk.in_region hz)),?_,
    (Hol.close (hq.trans (by norm_num))).scale ξ,?_⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hξ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hξ.2).trans (close hq)
  rw [norm_inv,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (scale hh ht).1

def beta (P Y : ℂ) := (1+P^2)/(1+Y^2)
def alpha (P Y V : ℂ) := (V-2*P*Y)/(1+Y^2)
def delta (P Y D V : ℂ) := D*(alpha P Y V + D*beta P Y)

theorem Input.denom (w : Input P Y D) : 1+Y^2 ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le w.angle.one)

theorem Input.beta_le (w : Input P Y D) : ‖beta P Y‖ ≤ 3 := by
  rw [beta,norm_div]
  refine (div_le_self (norm_nonneg _) w.angle.one).trans ((norm_add_le _ _).trans ?_)
  rw [norm_pow,norm_one]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) w.target 2]

theorem Input.alpha_le (w : Input P Y D) (hv : ‖V‖ ≤ 2) : ‖alpha P Y V‖ ≤ 9/2 := by
  rw [alpha,norm_div]
  refine (div_le_self (norm_nonneg _) w.angle.one).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_mul,norm_mul,Complex.norm_ofNat]
  linarith only [hv,mul_le_mul w.target w.tip (norm_nonneg _) (by norm_num)]

theorem Input.delta_le (w : Input P Y D) (hv : ‖V‖ ≤ 2) :
    ‖delta P Y D V‖ ≤ ‖D‖*5 := by
  rw [delta,norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_mul]
  linarith only [w.alpha_le hv,mul_le_mul w.step w.beta_le (norm_nonneg _) (by norm_num)]

theorem Input.small (w : Input P Y D) (hv : ‖V‖ ≤ 2) : ‖delta P Y D V‖ ≤ 3/4 := by
  linarith only [w.delta_le hv,w.step]

end
end VortexM2.FarQuad
