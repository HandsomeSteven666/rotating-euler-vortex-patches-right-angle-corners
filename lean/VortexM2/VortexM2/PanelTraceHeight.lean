import VortexM2.PanelTraceIntegral

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

def vertical (m : ℕ) (Z Y : ℂ) :=
  (turn m 0 Z Y - turn m 0 (-Z) Y) * (-Complex.I/2)

theorem vertical_real (m : ℕ) (d t : ℝ) :
    vertical m d t = ((mfoldPolarPoint m d t).im:ℂ) := by
  have he : mfoldPolarPoint m (-d) t = conj (mfoldPolarPoint m d t) := by
    rw [mfoldPolarPoint,mfoldPolarPoint,neg_div,polarUnit_neg,map_mul,Complex.conj_ofReal]
    rfl
  rw [vertical,← Complex.ofReal_neg,turn_real,turn_real,Primitive.center,Primitive.center,
    pow_zero,one_mul,one_mul,he]
  generalize mfoldPolarPoint m d t = z
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  ring

theorem vertical_holo {f : ℂ → ℂ} (hf : AnalyticAt ℂ f Z) (m : ℕ) :
    AnalyticAt ℂ (fun W => vertical m W (f W)) Z :=
  ((turn_holo analyticAt_id hf m 0).sub
    (turn_holo analyticAt_id.neg hf m 0)).mul analyticAt_const

theorem vertical_bound (hm : 2 ≤ m) (hz : |Z.im| ≤ 1) (hy : ‖Y‖ ≤ 4) :
    ‖vertical m Z Y‖ ≤ 27 := by
  have hl := (abs_le.mp ((Complex.abs_re_le_norm Y).trans hy)).1
  have hx := abs_le.mp hz
  have h1 := turn_size hm 0 (by linarith only [hl,hx.1] : -6 ≤ Z.im+Y.re)
  have h2 := turn_size hm 0 (show -6 ≤ (-Z).im+Y.re by
    rw [Complex.neg_im];linarith only [hl,hx.2])
  rw [vertical,norm_mul,norm_div,norm_neg,Complex.norm_I,Complex.norm_ofNat]
  linarith only [norm_sub_le (turn m 0 Z Y) (turn m 0 (-Z) Y),h1,h2]

theorem radial_bound (hm : 2 ≤ m) (hy : ‖Y‖ ≤ 4) :
    ‖Complex.exp (-(Y/m))‖ ≤ 9 := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hf : ‖Y/m‖ ≤ 2 := by
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (two_pos.trans_le hp)]
    linarith only [hp,hy]
  rw [Complex.norm_exp]
  have he := (le_abs_self _).trans (Complex.abs_re_le_norm (-(Y/m)))
  rw [norm_neg] at he
  refine (Real.exp_le_exp.mpr (he.trans hf)).trans ?_
  rw [show (2:ℝ) = (2:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Atlas.exp_one 2).trans (by norm_num)

end
end VortexM2.PanelTrace
