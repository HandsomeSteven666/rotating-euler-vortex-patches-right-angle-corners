import VortexM2.WisteriaTail

open Filter Set
namespace VortexM2.Wisteria
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog (Small ratio series piece)
open Cotinus (window)
open Maple (vector)
open Sorbus (time)
variable {C D Q W₀ T₀ : ℂ} {B₀ B₁ : ℕ → ℂ} {δ : ℝ}


def factor (e : ℝ) (n : ℕ) (B : ℕ → ℂ) :=
  2*((e:ℂ)*B n/(n:ℂ)+B (n+1)/(↑(n+1:ℕ):ℂ))/(↑(n+2:ℕ):ℂ)

def term (e : ℝ) (T : ℂ) (B : ℕ → ℂ) :=
  T^2*(B 1-(e:ℂ)*B 0/2)+∑ j ∈ Finset.range 30, (-T)^(j+3)*factor e (j+1) B

def mix (e : ℝ) (U : ℂ) (B : ℕ → ℂ) :=
  term e (-Maple.pick false U) B+term e (-Maple.pick true U) B

theorem form (e : ℝ) (T : ℂ) (A : ℕ → ℂ) :
    Cotinus.total 30 ((e:ℂ)*T) A =
      (e:ℂ)*term e T (fun n => (e:ℂ)^n*A n) := by
  rw [Cotinus.total,term,mul_add,Finset.mul_sum]
  refine congrArg₂ (·+·) (by ring) (Finset.sum_congr rfl ?_)
  intro j _
  rw [← mul_neg,mul_pow (e:ℂ),Cotinus.weight,factor]
  ring

def moments (m : ℕ) (F : ℝ → ℝ) (s : ℝ) (n : ℕ) :=
  Clover.direction m 0 s^2*(vector m F s)⁻¹^n

def scaled (x : ℝ) (B : ℕ → ℂ) (n : ℕ) := (x:ℂ)⁻¹^n*B n

theorem scale_law (hp : Profile m F M) (h : Band d x) :
    (fun n : ℕ => (↑(d/m:ℝ):ℂ)^n*(Clover.direction m 0 (d*x)^2*
        (Clover.direction m 0 (d*x)/((rad m (F (d*x)):ℂ)-Clover.direction m 0 (d*x)))^n)) =
      scaled x (moments m F (d*x)) := by
  have hc : Clover.direction m 0 (d*x) ≠ 0 := norm_pos_iff.mp (by rw [Ash.direction_norm];norm_num)
  have he : (↑(d/m:ℝ):ℂ) ≠ 0 := by exact_mod_cast (h.win.ratio hp.order.1).1.ne'
  have hh : (↑(d/m:ℝ):ℂ)*(Clover.direction m 0 (d*x)/
      ((rad m (F (d*x)):ℂ)-Clover.direction m 0 (d*x))) =
      (x:ℂ)⁻¹*(vector m F (d*x))⁻¹ := by
    rw [identity hp.order.1 h.phase.1 F,show (↑(d*x/m:ℝ):ℂ) = (↑(d/m:ℝ):ℂ)*x by push_cast;ring,
      div_eq_mul_inv (Clover.direction m 0 (d*x)),mul_inv,mul_inv,mul_inv]
    have hh := mul_inv_cancel₀ hc
    have ht := mul_inv_cancel₀ he
    linear_combination ((↑(d/m:ℝ):ℂ)*(↑(d/m:ℝ):ℂ)⁻¹*(x:ℂ)⁻¹*
      (vector m F (d*x))⁻¹)*hh + ((x:ℂ)⁻¹*(vector m F (d*x))⁻¹)*ht
  funext n
  rw [scaled,moments,mul_left_comm,← mul_pow,hh,mul_pow,mul_left_comm]

end
end VortexM2.Wisteria
