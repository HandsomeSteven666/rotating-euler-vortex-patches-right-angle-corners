import VortexM2.BoundaryLogModeCoeffs

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {f q : ℕ → ℝ}

theorem mul_real_error (hu : ‖u‖ ≤ a) (he : |x-y| ≤ e) :
    |2*u.re*x - 2*u.re*y| ≤ 2*a*e := by
  rw [← mul_sub,abs_mul,abs_mul,abs_of_pos two_pos]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm u).trans hu)
    two_pos.le) he (abs_nonneg _) (mul_nonneg two_pos.le ((norm_nonneg u).trans hu))

theorem CoefBound.change (h : CoefBound g t u) (hp : 0 ≤ e)
    (he : ∀ j ≤ n+1, |f j-q j| ≤ e) :
    |combine g u f n - combine g u q n| ≤ 200*((n:ℝ)+1)*t*e := by
  induction n with
  | zero =>
    rw [combine,combine,Nat.cast_zero]
    exact (mul_real_error h.first (he 1 le_rfl)).trans
      (by linarith only [mul_nonneg h.pos hp])
  | succ n ih =>
    have h0 := ih (fun j hj => he j (by omega))
    have h1 := mul_real_error (h.left n) (he n (by omega))
    have h2 := mul_real_error (h.center n) (he (n+1) (by omega))
    have h3 := mul_real_error (h.right n) (he (n+2) le_rfl)
    rw [combine,combine,add_sub_add_comm,add_sub_add_comm (combine g u f n + _),
      add_sub_add_comm (combine g u f n),Nat.cast_succ]
    refine (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h0 h1)) h2))
      h3).trans ?_)
    linarith only [mul_nonneg h.pos hp]

def farCost : ℝ := 1/10^18

theorem change_long (hm : 2 ≤ m) (hd : 1/2^200 ≤ d) (hh : 96*d ≤ Real.pi)
    (ht : t ∈ Icc 0 (5*d)) (hn : n ≤ 29)
    (he : ∀ j ≤ n+1, |f j-q j| ≤ 4*modeUnit) :
    let g := width m (96*d)
    let u := mfoldPolarPoint m d t
    |(m:ℝ)/d^2*combine g u f n - (m:ℝ)/d^2*combine g u q n| ≤ farCost := by
  have hv := joint_base hd
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hi : (n:ℝ) ≤ 29 := by exact_mod_cast hn
  have hb := (coef_site hm hv hh ht).change (by unfold modeUnit;positivity) he
  dsimp only
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)/d^2)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  calc
    _ = 200*((n:ℝ)+1)*(4*modeUnit)/d := by field_simp;ring
    _ ≤ _ := by
      rw [div_le_iff₀ hv,farCost,modeUnit]
      linarith only [hd,hi]

end
end VortexM2.BoundaryLog
