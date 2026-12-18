import VortexM2.AcerPowers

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

def first (R : ℂ) := R-1/2
def next (R : ℂ) := -(2*R+R^2)/3
def rest (R p : ℂ) := R^2/2+(2-p)*R^3/3
def series3 (c p R : ℂ) := c^2*p^2*(first R+p*next R)

theorem polynomial (p c w v : ℂ) (h : w*v = c) :
    ((w+c)^2-((1-p)*c)^2)*(-(p*v)^2/2+(p*v)^3/3)+(1-(1-p)^2)*c^2*(p*v)-
      series3 c p v = c^2*p^4*rest v p := by
  subst c
  unfold series3 first next rest
  ring

theorem three (z : ℂ) : Complex.logTaylor 4 z-z = -z^2/2+z^3/3 := by
  norm_num [Complex.logTaylor,Finset.sum_range_succ]
  ring

theorem identity (hc : (r:ℂ)-C ≠ 0) (u : ℂ) :
    series 2 u C r-series3 C (1-u) (C/((r:ℂ)-C)) =
      C^2*(1-u)^4*rest (C/((r:ℂ)-C)) (1-u) := by
  have hh := polynomial (1-u) C ((r:ℂ)-C) (C/((r:ℂ)-C)) (mul_div_cancel₀ _ hc)
  rw [sub_add_cancel,sub_sub_cancel] at hh
  simp only [series,show 2+2 = (4:ℕ) by decide,three,ratio,mul_div_assoc]
  simpa only [mul_div_assoc] using hh

theorem log_tail (hz : ‖z‖ ≤ 1/4) :
    ‖Complex.log (1+z)-Complex.logTaylor 4 z‖ ≤ ‖z‖^4 := by
  have he := Complex.norm_log_sub_logTaylor_le 3 (z:=z) (by linarith only [hz])
  refine he.trans ?_
  have hn : 0 < 1-‖z‖ := by linarith only [hz]
  have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2)
    (show 1/2 ≤ 1-‖z‖ by linarith only [hz])
  rw [one_div] at hu
  norm_num at hu
  rw [div_le_iff₀ (by positivity)]
  simpa using mul_le_mul_of_nonneg_left (hu.trans (show (2:ℝ) ≤ 3+1 by norm_num))
    (pow_nonneg (norm_nonneg z) 4)

end
end VortexM2.Acer
