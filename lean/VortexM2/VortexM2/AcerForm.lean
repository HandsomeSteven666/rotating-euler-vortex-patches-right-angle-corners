import VortexM2.AcerApprox

open Filter Set
namespace VortexM2.Acer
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

open Aspen (linear)
open BoundaryLog (Small ratio series piece)
open Lens (root)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}

variable {Q : ℂ}

def sum (e h : ℝ) (ω U Q : ℂ) :=
  ω^2*((e:ℂ)*moment 2 U*(phase h*first Q)+(e:ℂ)^2*moment 3 U*(phase h*next Q))

def approx (e h : ℝ) (ω U : ℂ) :=
  ω^2*((e:ℂ)*moment 2 U*line ω h+(e:ℂ)^2*moment 3 U*next (initial ω))

theorem Model.cost (v : Model ω V Q h) (he : e ∈ Ioc (0:ℝ) (9/10^9))
    (ha : ‖moment 2 U‖ ≤ 1) (hb : ‖moment 3 U‖ ≤ 9) :
    ‖sum e h ω U Q-Acer.approx e h ω U‖ ≤ 119/10^17 := by
  rw [sum,Acer.approx,← mul_sub,add_sub_add_comm,← mul_sub,← mul_sub,norm_mul,norm_pow,v.unit,
    one_pow,one_mul]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he.1]
  have hv := v.front.trans (mul_le_mul_of_nonneg_left v.step.2 (by norm_num))
  have hw := v.back.trans (mul_le_mul_of_nonneg_left v.step.2 (by norm_num))
  exact (add_le_add
    (mul_le_mul (mul_le_mul he.2 ha (norm_nonneg _) (by norm_num)) hv
      (norm_nonneg _) (by norm_num))
    (mul_le_mul (mul_le_mul (pow_le_pow_left₀ he.1.le he.2 2) hb (norm_nonneg _) (by norm_num))
      hw (norm_nonneg _) (by norm_num))).trans (by norm_num)

theorem sum_eq (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) (Q : ℂ) :
    let e := d/m
    let c := Clover.direction m k (d*x)
    branch e c (shift m F d false) Q+branch e c (shift m F d true) Q =
      sum e (e*x) (root m k) (Maple.vector m F d) Q := by
  dsimp only [branch,shift,sum,moment,phase]
  rw [Ash.direction_eq,show d*x/m = d/m*x by ring]
  ring

def predicted (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) :=
  (approx (d/m) (d/m*x) (root m k) (Maple.vector m F d)).re

theorem one (hp : Profile m F M) (hd : tiny d) (hx : x ∈ Icc start 96)
    (hk : k ∈ Ico 1 m) :
    |pieceAt m F d k x-predicted m k F d x| ≤ 12/10^16 := by
  have he := Elm.split_pair (model hp hd hx hk false) (model hp hd hx hk true)
  rw [sum_eq] at he
  have hh := (actual hp hd hx hk).cost (hd.ratio hp.order.1) (second hp hd) (third hp hd)
  have hu := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.sub_re] at hu
  exact (abs_sub_le _ _ _).trans ((add_le_add he hu).trans (by norm_num : _ ≤ (12:ℝ)/10^16))

end
end VortexM2.Acer
