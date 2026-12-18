import VortexM2.AcerCubic

open Filter Set
namespace VortexM2.Ulmus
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
open Lens (root)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}

/-- Normalized sixth order expansion, indexed by powers of the outer displacement. -/
def second (R : ℂ) := R-1/2
def third (R : ℂ) := -(2*R+R^2)/3
def fourth (R : ℂ) := R^2/4+R^3/6
def fifth (R : ℂ) := -(2*R^3/15+R^4/10)
def sixth (R : ℂ) := R^4/12+R^5/15

def rest (R p : ℂ) := -(R^5/5+(2-p)*R^6/6)
def series6 (c p R : ℂ) :=
  c^2*(p^2*second R+p^3*third R+p^4*fourth R+p^5*fifth R+p^6*sixth R)

theorem polynomial (p c w v : ℂ) (h : w*v = c) :
    ((w+c)^2-((1-p)*c)^2)*
      (-(p*v)^2/2+(p*v)^3/3-(p*v)^4/4+(p*v)^5/5-(p*v)^6/6)
      +(1-(1-p)^2)*c^2*(p*v)-series6 c p v = c^2*p^7*rest v p := by
  subst c
  unfold series6 second third fourth fifth sixth rest
  ring

theorem six (z : ℂ) : Complex.logTaylor 7 z-z = -z^2/2+z^3/3-z^4/4+z^5/5-z^6/6 := by
  norm_num [Complex.logTaylor,Finset.sum_range_succ]
  ring

theorem identity (hc : (r:ℂ)-C ≠ 0) (u : ℂ) :
    series 5 u C r-series6 C (1-u) (C/((r:ℂ)-C)) =
      C^2*(1-u)^7*rest (C/((r:ℂ)-C)) (1-u) := by
  have hh := polynomial (1-u) C ((r:ℂ)-C) (C/((r:ℂ)-C)) (mul_div_cancel₀ _ hc)
  rw [sub_add_cancel,sub_sub_cancel] at hh
  simp only [series,show 5+2 = (7:ℕ) by decide,six,ratio,mul_div_assoc]
  simpa only [mul_div_assoc] using hh

theorem log_tail (hz : ‖z‖ ≤ 1/4) :
    ‖Complex.log (1+z)-Complex.logTaylor 7 z‖ ≤ ‖z‖^7 := by
  have he := Complex.norm_log_sub_logTaylor_le 6 (z:=z) (by linarith only [hz])
  refine he.trans ?_
  have hn : 0 < 1-‖z‖ := by linarith only [hz]
  have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2)
    (show 1/2 ≤ 1-‖z‖ by linarith only [hz])
  rw [one_div] at hu
  norm_num at hu
  rw [div_le_iff₀ (by positivity)]
  simpa using mul_le_mul_of_nonneg_left (hu.trans (show (2:ℝ) ≤ 6+1 by norm_num))
    (pow_nonneg (norm_nonneg z) 7)

end
end VortexM2.Ulmus
