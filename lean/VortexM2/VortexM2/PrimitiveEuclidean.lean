import VortexM2.PrimitiveLog

open Set MeasureTheory Filter
namespace VortexM2.Primitive
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

def moved (x p b : ℝ) := logAnti x (b-p) - logAnti x (-p)
def plane (p u q : ℝ) := 2*logAnti u (u*q) - moved (u-1) p (u*q) -
  moved (u+1) p (u*q) - p*(2*Real.log (1+q^2))

theorem moved_eq (hx : x ≠ 0) (p b : ℝ) : Flat.moving x p b = moved x p b := by
  rw [Flat.moving,intervalIntegral.integral_comp_sub_right (Flat.logN x),log_integral hx,
    zero_sub,moved]

theorem radial_eq (hu : 0 < u) (q : ℝ) :
    (∫ v in (0:ℝ)..u*q, Flat.radial u v) = 2*Real.log (1+q^2) := by
  have hd (v : ℝ) : HasDerivAt (fun y => 2*Real.log (u^2+y^2)) (Flat.radial u v) v := by
    have hn : 0 < u^2 + v^2 := by positivity
    convert ((((hasDerivAt_pow 2 v).const_add (u^2)).log hn.ne').const_mul 2) using 1
    rw [Flat.radial,Flat.norm2]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    ((Flat.radial_cont hu).intervalIntegrable _ _),
    show u^2+(u*q)^2=u^2*(1+q^2) by ring,Real.log_mul (by positivity) (by positivity)]
  simp only [sq,zero_mul,add_zero]
  ring

theorem plane_eq (hu : 0 < u) (hn : u ≠ 1) (p q : ℝ) :
    M2Tail.column p u q = plane p u q := by
  rw [M2Tail.column,Flat.part_eq hu hn,radial_eq hu,log_integral hu.ne',
    moved_eq (sub_ne_zero.mpr hn),moved_eq (add_pos hu zero_lt_one).ne',plane]
  simp [logAnti]

def sectionAt (P : ℝ → ℝ) (z u : ℝ) :=
  plane (mellinQ P z) u (Flat.profile P z u)

def localValue (P : ℝ → ℝ) (z : ℝ) := ∫ u in (0:ℝ)..Bridge.R, sectionAt P z u

theorem special_eq (P : ℝ → ℝ) (z : ℝ) : Flat.special P z = localValue P z := by
  rw [Flat.special,localValue,intervalIntegral.integral_of_le Bridge.rp.le,
    intervalIntegral.integral_of_le Bridge.rp.le]
  apply integral_congr_ae
  have hh : ∀ᵐ u ∂volume.restrict (Ioc 0 Bridge.R), u ≠ 1 :=
    ae_restrict_of_ae (by rw [ae_iff];simp)
  filter_upwards [hh,ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with u hn hu
  exact plane_eq hu.1 hn _ _

end
end VortexM2.Primitive
