import VortexM2.CanopyBase

open Set MeasureTheory Filter
namespace VortexM2.Canopy
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Bridge
variable {T D : ℂ} {p q : ℝ}

theorem factor_real (x L : ℝ) :
    factor x L = ((1-x*Limit.angle L/(2*Real.pi):ℝ):ℂ) := by
  have hp := Real.pi_pos
  rw [factor,decay,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_exp]
  unfold Limit.angle
  push_cast
  have hn : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp [hn]
  ring

theorem coord_real (hx : 0 < x) (hh : x*Limit.angle L ∈ Ioc 0 Real.pi) :
    coord x L = (centerZ (x*Limit.angle L):ℂ) := by
  have hp := Real.pi_pos
  have hu : 0 < 1-x*Limit.angle L/(2*Real.pi) := by
    rw [sub_pos,div_lt_one (by positivity)]
    linarith only [hh.2,hp]
  have hb : centerArg (x*Limit.angle L) =
      2*x*Real.exp (1-L)*(1-x*Limit.angle L/(2*Real.pi)) := by
    rw [centerArg,centerA,Limit.angle]
    field_simp
    ring
  have he : ell (x*Limit.angle L) =
      L-Real.log (2*x)-Real.log (1-x*Limit.angle L/(2*Real.pi)) := by
    rw [ell,hb,Real.log_mul (by positivity) hu.ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [coord,den,factor_real,← Complex.ofReal_log hu.le,z_eq hh,he,
    Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_sub]

theorem lift_real (hg : Frame (Hol.source A) F M) (hx : 0 < x)
    (hh : x*Limit.angle L ∈ Ioc 0 Real.pi) :
    lift A x L = ((F (x*Limit.angle L)/Limit.angle L:ℝ):ℂ) := by
  have hp : 0 < Limit.angle L := by unfold Limit.angle;positivity
  rw [lift,response,coord_real hx hh,Disk.q_real,factor_real,hg.graph _ hh,Hol.source,centerA]
  have he : (Limit.angle L:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp [he]
  ring

end
end VortexM2.Canopy
