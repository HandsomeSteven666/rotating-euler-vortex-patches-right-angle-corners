import VortexM2.BoundaryLogModeSamples

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

structure CoefBound (g t : ℝ) (u : ℂ) : Prop where
  pos : 0 ≤ t
  first : ‖start g u‖ ≤ 12*t
  left : ∀ i, ‖lead g u i‖ ≤ 24*t
  center : ∀ i, ‖middle g u i‖ ≤ 48*t
  right : ∀ i, ‖last g u i‖ ≤ 12*t

theorem coef_bound (hp : 0 < g) (hg : g ≤ 1) (he : g = 24*t)
    (hu : ‖u‖ ≤ 1) (hv : ‖1-u‖ ≤ 6*t) (hw : ‖unitStep g u‖ ≤ 1/4) : CoefBound g t u := by
  have hs := unit_square hu hv
  have hb (i : ℕ) : ‖term g u (i+2)‖ ≤ 1 := mode_coef (by omega) hw
  constructor
  · linarith only [hp,he]
  · rw [start,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw.trans (by norm_num))).trans hs
  · intro i
    rw [lead,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    refine (mul_le_of_le_one_left (sq_nonneg _) (hb i)).trans ?_
    rw [sq]
    exact (mul_le_of_le_one_right hp.le hg).trans_eq he
  · intro i
    rw [middle,norm_mul,norm_mul (2:ℂ),Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp]
    exact (mul_le_of_le_one_left (by positivity) (hb i)).trans_eq (by linarith only [he])
  intro i
  rw [last,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb i)).trans hs

theorem coef_site (hm : 2 ≤ m) (hd : 0 < d) (hh : 96*d ≤ Real.pi) (ht : t ∈ Icc 0 (5*d)) :
    CoefBound (width m (96*d)) (d/m) (mfoldPolarPoint m d t) := by
  have hn := le_trans (by decide : 1 ≤ 2) hm
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hg : width m (96*d) ≤ 1 := by
    rw [width,div_le_iff₀ (by positivity)]
    linarith only [hp,hh,Real.pi_lt_four]
  have hv := step_le m hd.le ht.1 ht.2
  rw [mul_div_assoc] at hv
  exact coef_bound (width_pos hn (by positivity)) hg (by unfold width;ring)
    (motion_le m d ht.1) hv (unit_bound hn hd ht.1 ht.2)

end
end VortexM2.BoundaryLog
