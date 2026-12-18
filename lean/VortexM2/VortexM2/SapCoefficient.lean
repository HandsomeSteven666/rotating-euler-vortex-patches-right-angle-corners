import VortexM2.SapPole
import VortexM2.BoundaryLogModeChange

open Set MeasureTheory Filter
namespace VortexM2.Sap
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog
open Primitive (rad)
variable {g : ℝ}

theorem step_small (m : ℕ) (hd : 0 ≤ d) (ht : 0 ≤ t) (hb : t ≤ 2*d) :
    ‖1-mfoldPolarPoint m d t‖ ≤ 3*d/m := by
  have hg : ‖1-polarUnit (d/m)‖ ≤ d/m := by
    apply le_of_sq_le_sq _ (div_nonneg hd (Nat.cast_nonneg _))
    rw [chord]
    linarith only [one_sub_cos_le_quad (d/m)]
  have hh : ‖(1:ℂ)-(rad m t:ℂ)‖ ≤ t/m := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Primitive.rad,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (div_nonneg ht (Nat.cast_nonneg _)))))]
    linarith only [Real.add_one_le_exp (-(t/m))]
  have he := dist_triangle (1:ℂ) (polarUnit (d/m)) (mfoldPolarPoint m d t)
  simp only [dist_eq_norm_sub] at he
  refine he.trans ?_
  rw [show polarUnit (d/m)-mfoldPolarPoint m d t =
      (1-(rad m t:ℂ))*polarUnit (d/m) by rw [sub_mul,one_mul];rfl,
    norm_mul,polarUnit_norm,mul_one]
  refine (add_le_add hg hh).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hb]) (Nat.cast_nonneg _)

structure Bounds (g t : ℝ) (u : ℂ) : Prop where
  pos : 0 ≤ t
  first : ‖start g u‖ ≤ 3/4*t
  left : ∀ i, ‖lead g u i‖*8^i ≤ 3/16*t
  center : ∀ i, ‖middle g u i‖*8^i ≤ 3/8*t
  right : ∀ i, ‖last g u i‖*8^(i+1) ≤ 3/8*t

theorem term_small (hw : ‖unitStep g u‖ ≤ 1/8) (i : ℕ) :
    ‖term g u (i+2)‖*8^i ≤ 1/128 := by
  have hp : 2 ≤ ((i+2:ℕ):ℝ) := by push_cast;linarith only [Nat.cast_nonneg (α:=ℝ) i]
  rw [term,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_pow,
    Complex.norm_natCast]
  have he := (div_le_div_of_nonneg_left (by positivity : 0 ≤ ‖unitStep g u‖^(i+2))
    (by norm_num : (0:ℝ) < 2) hp).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw (i+2)) (by norm_num))
  refine (mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 8^i)).trans ?_
  rw [pow_add,one_div,inv_pow]
  norm_num
  rw [div_mul_eq_mul_div,mul_right_comm,inv_mul_cancel₀ (by positivity : (8:ℝ)^i ≠ 0)]
  norm_num

theorem bounds (hp : 0 < g) (hg : g ≤ 1) (he : g = 24*t)
    (hu : ‖u‖ ≤ 1) (hv : ‖1-u‖ ≤ 3*t) (hw : ‖unitStep g u‖ ≤ 1/8) : Bounds g t u := by
  have ht : 0 ≤ t := by linarith only [hp,he]
  have hs : ‖1-u^2‖ ≤ 6*t := by
    rw [show 1-u^2 = (1-u)*(1+u) by ring,norm_mul]
    have hh : ‖1+u‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one];linarith only [hu])
    exact (mul_le_mul hv hh (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨ht,?_,?_,?_,?_⟩
  · rw [start,norm_mul]
    exact (mul_le_mul hs hw (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · intro i
    rw [lead,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      mul_right_comm]
    have hh := mul_le_mul (term_small hw i) (pow_le_of_le_one hp.le hg
      (by decide : (2:ℕ) ≠ 0)) (sq_nonneg _) (by norm_num)
    exact hh.trans_eq (by rw [he];ring)
  · intro i
    rw [middle,norm_mul,norm_mul (2:ℂ),Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (term_small hw i) (by positivity : 0 ≤ 2*g)).trans_eq
      (by rw [he];ring)
  intro i
  rw [last,norm_mul,pow_succ (8:ℝ) i,← mul_assoc,mul_right_comm]
  have hx := mul_le_mul_of_nonneg_right (mul_le_mul (term_small hw i) hs (norm_nonneg _)
    (by norm_num)) (by norm_num : (0:ℝ) ≤ 8)
  linarith only [hx]

theorem site (hm : 2 ≤ m) (hd : 0 < d) (hh : 96*d ≤ Real.pi) (ht : t ∈ Icc 0 (2*d)) :
    Bounds (width m (96*d)) (d/m) (mfoldPolarPoint m d t) := by
  have hn := le_trans (by decide : 1 ≤ 2) hm
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hg : width m (96*d) ≤ 1 := by
    rw [width,div_le_iff₀ (by positivity)]
    linarith only [hp,hh,Real.pi_lt_four]
  have hv := step_small m hd.le ht.1 ht.2
  rw [mul_div_assoc] at hv
  have he := width_pos hn (show 0 < 96*d by positivity)
  have hu : width m (96*d) = 24*(d/m) := by unfold width;ring
  refine bounds he hg hu (motion_le m d ht.1) hv ?_
  rw [unitStep,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,div_le_iff₀ he,hu]
  exact hv.trans_eq (by ring)

end
end VortexM2.Sap
