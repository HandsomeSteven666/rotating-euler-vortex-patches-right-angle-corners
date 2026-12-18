import VortexM2.FrondSignal

open Filter
namespace VortexM2.Frond
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (prod mass mass_pos)
open Disk (value)
open Mask (pack radix)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Polynomial (derivative)
open Sap (coeffs terms knot)

def position (i : ℕ) (t : ℝ) := 2/Sap.span i*(t-knot i)-1

def time (i : ℕ) (x : ℝ) := knot i+Sap.span i/2*(x+1)

theorem time_eq (i : ℕ) (t : ℝ) : time i (position i t) = t := by
  have hp := Sap.positive i
  rw [time,position,sub_add_cancel]
  field_simp
  ring

theorem position_mem (ht : t ∈ Set.Icc (knot i) (knot (i+1))) :
    position i t ∈ Set.Icc (-1:ℝ) 1 := by
  have hp := Sap.positive i
  have hh : t-knot i ≤ Sap.span i := by unfold Sap.span;linarith only [ht.2]
  rw [position]
  constructor
  · linarith only [mul_nonneg (show 0 ≤ 2/Sap.span i by positivity) (sub_nonneg.mpr ht.1)]
  · have hv := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2/Sap.span i)
    rw [div_mul_cancel₀ _ hp.ne'] at hv
    linarith only [hv]

theorem speed_eq (hi : i < 10) : (speed i:ℝ) = 32*(2/Sap.span i) := by
  interval_cases i <;> norm_num [speed,Sap.span,knot]

def costScale (n : ℕ) := (2:ℝ)^(106-3*n)

theorem lhs_eq (hi : i < 10) (hn : n < 10) (m : ℕ) (t : ℝ) :
    costScale n*Grove.lhs m n i t =
      speed i*((terms 0 (coeffs m n i)).derivative.eval (position i t))+
      16*n*(2*(terms 0 (coeffs m n i)).eval (position i t)) := by
  have he : costScale n = 32*(2:ℝ)^(101-3*n) := by
    rw [costScale,show 106-3*n=5+(101-3*n) by omega,pow_add]
    norm_num
  simp only [Grove.lhs,Sap.slope,Sap.curve,Sap.segment,Polynomial.derivative_C_mul,
    Polynomial.derivative_comp,Polynomial.derivative_sub,Polynomial.derivative_one,
    Polynomial.derivative_X,Polynomial.derivative_C,Polynomial.eval_C,Polynomial.eval_comp,
    Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_sub,Polynomial.eval_one,
    Polynomial.eval_zero,he,speed_eq hi,position]
  have hp : (2:ℝ)^(101-3*n) ≠ 0 := by positivity
  generalize (2:ℝ)^(101-3*n) = a at hp ⊢
  ring_nf
  simp only [← mul_assoc,mul_inv_cancel₀ hp,one_mul]

theorem left_ok (hi : i < 10) (hn : n < 10) (hp : (coeffs m n i).length ≤ 65) :
    Exact field (left m n i) (fun x => costScale n*Grove.lhs m n i (time i x)) := by
  have h1 := exact_deriv (k:=field) (D:=64) (by decide) hp
  have h2 := exact_cheb field (D:=64) hp
  apply ((h1.scale (speed i)).plus (h2.scale (16*n))).congr
  intro x
  have hx : position i (time i x) = x := by
    have he := Sap.positive i
    rw [position,time,add_sub_cancel_left]
    field_simp
    ring
  rw [lhs_eq hi hn,hx]
  push_cast
  rfl

end
end VortexM2.Frond
