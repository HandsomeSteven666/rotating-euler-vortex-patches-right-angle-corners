import VortexM2.BoundaryLogDiscBands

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


def turn (m k : ℕ) (X Y : ℂ) : ℂ :=
  Complex.exp (((((2*Real.pi*k:ℝ):ℂ)+X)*Complex.I-Y)/m)

theorem turn_split (m k : ℕ) (X Y : ℂ) : turn m k X Y =
    (rad m (X.im+Y.re):ℂ)*polarUnit (Orbit.angle m k (X.re-Y.im)) := by
  apply Complex.ext <;> simp [turn,Complex.exp_re,Complex.exp_im,Primitive.rad,polarUnit,
    Orbit.angle,Complex.mul_I_re,Complex.mul_I_im,← neg_add,add_sub_assoc,neg_div] <;> left <;> ring

theorem turn_real (m k : ℕ) (x y : ℝ) :
    turn m k x y = Primitive.center m k x y := by
  simp only [turn_split,Complex.ofReal_re,Complex.ofReal_im,zero_add,sub_zero,center]

theorem turn_holo (hf : AnalyticAt ℂ f Z) (hg : AnalyticAt ℂ g₁ Z) (m k : ℕ) :
    AnalyticAt ℂ (fun W => turn m k (f W) (g₁ W)) Z := by
  unfold turn
  simp only [div_eq_mul_inv]
  exact (((((analyticAt_const.add hf).mul analyticAt_const).sub hg).mul analyticAt_const)).cexp

theorem turn_scale (m k : ℕ) (x y t : ℝ) :
    (rad m y:ℂ) * turn m k x ((t:ℂ)-y) = Primitive.center m k x t := by
  rw [← turn_real,Primitive.rad,Complex.ofReal_exp,turn,turn,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem turn_log (m k : ℕ) (x y t : ℝ) (hz : 1-turn m k x ((t:ℂ)-y) ≠ 0) :
    Complex.log ((rad m y:ℂ)-Primitive.center m k x t) =
    (Real.log (rad m y):ℂ)+Complex.log (1-turn m k x ((t:ℂ)-y)) := by
  rw [← Complex.log_ofReal_mul (show 0 < rad m y from Real.exp_pos _) hz,
    mul_sub,mul_one,turn_scale]

end
end VortexM2.BoundaryLog
