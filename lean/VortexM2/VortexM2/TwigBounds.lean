import VortexM2.TwigStep

open Set MeasureTheory Filter
namespace VortexM2.Twig
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog
variable {g : ℝ}

structure Bounds (g t : ℝ) (u : ℂ) : Prop where
  pos : 0 ≤ t
  first : ‖start g u‖ ≤ t
  left : ∀ i, ‖lead g u i‖*weight i ≤ 1/4*t
  center : ∀ i, ‖middle g u i‖*weight i ≤ 1/2*t
  right : ∀ i, ‖last g u i‖*weight (i+1) ≤ 3/5*t

theorem bounds (hp : 0 < g) (hg : g ≤ 1) (he : g = 24*t)
    (hu : ‖u‖ ≤ 1) (hv : ‖1-u‖ ≤ 3*t) (hw : ‖unitStep g u‖ ≤ 1/base) : Bounds g t u := by
  have ht : 0 ≤ t := by linarith only [hp,he]
  have hs : ‖1-u^2‖ ≤ 6*t := by
    rw [show 1-u^2 = (1-u)*(1+u) by ring,norm_mul]
    have hh : ‖1+u‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one];linarith only [hu])
    exact (mul_le_mul hv hh (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨ht,?_,?_,?_,?_⟩
  · rw [start,norm_mul]
    exact (mul_le_mul hs hw (norm_nonneg _) (by positivity)).trans
      (by unfold base;linarith only [ht])
  · intro i
    rw [lead,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      mul_right_comm]
    have hh := mul_le_mul (lower_coef hw i) (pow_le_of_le_one hp.le hg
      (by decide : (2:ℕ) ≠ 0)) (sq_nonneg _) (by unfold base;norm_num)
    exact hh.trans (by rw [he];unfold base;linarith only [ht])
  · intro i
    rw [middle,norm_mul,norm_mul (2:ℂ),Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (lower_coef hw i) (by positivity : 0 ≤ 2*g)).trans
      (by rw [he];unfold base;linarith only [ht])
  intro i
  rw [last,norm_mul,mul_right_comm]
  exact (mul_le_mul (coefficient hw i) hs (norm_nonneg _)
    (by unfold base;norm_num)).trans (by unfold base;linarith only [ht])

theorem site (hm : 2 ≤ m) (hd : 0 < d) (hh : 96*d ≤ Real.pi) (ht : t ∈ Icc 0 (2*d)) :
    Bounds (width m (96*d)) (d/m) (mfoldPolarPoint m d t) := by
  have hn := le_trans (by decide : 1 ≤ 2) hm
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hg : width m (96*d) ≤ 1 := by
    rw [width,div_le_iff₀ (by positivity)]
    linarith only [hp,hh,Real.pi_lt_four]
  have hv := Sap.step_small m hd.le ht.1 ht.2
  rw [mul_div_assoc] at hv
  have he := width_pos hn (show 0 < 96*d by positivity)
  exact bounds he hg (by unfold width;ring) (motion_le m d ht.1) hv (bound_unit hm hd ht)

end
end VortexM2.Twig
