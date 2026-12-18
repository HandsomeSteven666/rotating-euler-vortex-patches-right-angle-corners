import VortexM2.RowanChecks

open Set hiding prod
namespace VortexM2.Rowan
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load Exact shape sheet select)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y t a₀ b₀ h l ε δ : ℝ} {v₀ : Grid} {Z W X Y : ℂ}

open Alder (value drift diagonal diagonal_ok grad grad_eq drift_ok transport project project_range)
def g (m : ℕ) := if m = 2 then slope2 else slope3
def realAt (m : ℕ) := if m = 2 then real2 else real3
def imagAt (m : ℕ) := if m = 2 then imag2 else imag3

def vector (m : ℕ) (x y : ℝ) : ℂ := ⟨(realAt m).atPoint x y,(imagAt m).atPoint x y⟩

def outer (y : ℝ) := 102+25*y
def inner (x : ℝ) := (53+21*x)/16
def time (x y : ℝ) := outer y-inner x
def site (x y : ℝ) := Limit.angle (1+outer y)*Real.exp (inner x)

theorem site_eq (x y : ℝ) : site x y = Grove.angle (time x y) := by
  rw [site,Limit.angle,Grove.angle,time,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem position_eq (x y : ℝ) : Frond.position 9 (time x y) = arg x y := by
  norm_num [Frond.position,Sap.span,Sap.knot,time,outer,inner,arg]
  ring

theorem time_mem (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    time x y ∈ Icc (Sap.knot 9) (Sap.knot (9+1)) := by
  norm_num [time,inner,outer,Sap.knot]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem tests (hm : m ∈ Icc 2 3) :
    test (g m) (Frond.lift (Birch.word m 9)) = true ∧
    test (realAt m) (Petal.entries (Petal.re m 9)) = true ∧
    test (imagAt m) (Petal.entries (Petal.im m 9)) = true := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm;omega
  rcases he with rfl|rfl
  · exact ⟨g2,u2,v2⟩
  · exact ⟨g3,u3,v3⟩

theorem slope_error (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    |(g m).atPoint x y-Maple.slope (Sepal.source m) (site x y)| ≤ 1/2^78 := by
  have hh := sound (tests hm).1 hx hy
  rw [← position_eq] at hh
  rw [site_eq]
  have ht := Birch.uniform hm (by decide : 9 < 10) (time_mem hx hy)
  exact (abs_sub_le _ _ _).trans ((add_le_add hh ht).trans (by norm_num))

theorem vector_error {F : ℝ → ℝ} (hp : Pollen.Profile m F)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖Maple.vector m F (site x y)-vector m x y‖ ≤ 1/2^76 := by
  have hu := sound (tests hp.order).2.1 hx hy
  have hv := sound (tests hp.order).2.2 hx hy
  rw [← position_eq,abs_sub_comm] at hu hv
  have hh : ‖Petal.vector m 9 (time x y)-vector m x y‖ ≤ 1/2^80 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im]
    exact (add_le_add hu hv).trans (by norm_num)
  have ht := Maple.accurate hp (by decide : 9 < 10) (time_mem hx hy)
  rw [site_eq]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ht hh).trans (by norm_num))

end
end VortexM2.Rowan
