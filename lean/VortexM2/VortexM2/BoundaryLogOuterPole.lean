import VortexM2.BoundaryLogSamples

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {A : Wall.Poly} {Z X Y : ℂ} {M : ℝ} {f g₁ : ℂ → ℂ}


def fraction (g : ℝ) (z : ℂ) := (g:ℂ)*z/(1-z)

theorem pole_turn (m k : ℕ) (s t g : ℝ) :
    fraction g (turn m k s (-(t:ℂ))) =
    pole g (polarUnit (Orbit.angle m k s)) (rad m t) := by
  have h := turn_scale m k s t 0
  rw [Complex.ofReal_zero,zero_sub,Orbit.center_eq] at h
  have hr : (rad m t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [fraction,pole,← h,← mul_one_sub,← mul_assoc,mul_comm (g:ℂ) (rad m t:ℂ),
    mul_assoc,mul_div_mul_left _ _ hr]

theorem fraction_bound (hm : 1 ≤ m) (hh : 0 < h)
    (ha : Away (h/2) (X.re-Y.im)) (k : ℕ) :
    1-turn m k X Y ≠ 0 ∧ ‖fraction (width m h) (turn m k X Y)‖ ≤ 2 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ht : 0 < rad m (X.im+Y.re) := Real.exp_pos _
  have hb := orbit_gap hm (half_pos hh) ha ht.le zero_le_one k
  rw [Complex.ofReal_one] at hb
  have hn := lt_of_lt_of_le (by positivity) hb
  rw [turn_split]
  refine ⟨norm_pos_iff.mp hn,?_⟩
  rw [fraction,norm_div,norm_mul,norm_mul,polarUnit_norm,mul_one,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht,abs_of_pos (width_pos hm hh),
    div_le_iff₀ hn,width]
  exact le_trans (by apply le_of_eq;ring) (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))

theorem phase_safe (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hz : Atlas.Region s Z) (hh : 0 < h) (hl : h ≤ s) :
    Away (h/2) (Z.re-(-Atlas.graph A Z).im) := by
  have he := (Complex.abs_re_le_norm _).trans hz.close
  rw [Complex.sub_re,Complex.ofReal_re,abs_le] at he
  have hb := abs_le.mp (Atlas.level ht hg hz).imag
  rw [Complex.neg_im]
  unfold Away
  rw [abs_of_pos (by linarith only [hh,hl,hb.1,he.1] : 0 < Z.re- -(Atlas.graph A Z).im)]
  constructor <;> linarith only [hh,hl,hb.1,hb.2,he.1,he.2,hz.phase.2]

end
end VortexM2.BoundaryLog
