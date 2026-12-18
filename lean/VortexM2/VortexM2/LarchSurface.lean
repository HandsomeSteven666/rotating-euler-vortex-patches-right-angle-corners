import VortexM2.LarchChecks

open Set hiding prod
namespace VortexM2.Larch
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

open Alder (Input outer inner project)
variable {side : Bool}
def g (m : ℕ) (b : Bool) := if m = 2 then (if b then slope21 else slope20)
  else if b then slope31 else slope30
def realAt (m : ℕ) (b : Bool) := if m = 2 then (if b then real21 else real20)
  else if b then real31 else real30
def imagAt (m : ℕ) (b : Bool) := if m = 2 then (if b then imag21 else imag20)
  else if b then imag31 else imag30

def vector (m : ℕ) (b : Bool) (x y : ℝ) : ℂ :=
  ⟨(realAt m b).atPoint x y,(imagAt m b).atPoint x y⟩
def factor (m : ℕ) (b : Bool) (x y : ℝ) : ℂ := ((g m b).atPoint x y:ℂ)+Complex.I

def tau (b : Bool) (x : ℝ) := base b+inner x
def step (b : Bool) (x : ℝ) := Real.exp (tau b x)
def time (b : Bool) (x y : ℝ) := outer y-tau b x
def site (b : Bool) (x y : ℝ) := Willow.phase y*step b x

theorem site_eq (b : Bool) (x y : ℝ) : site b x y = Grove.angle (time b x y) := by
  rw [site,Willow.phase,Limit.angle,Grove.angle,time,step,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem position_eq (b : Bool) (x y : ℝ) : Frond.position 9 (time b x y) = arg b x y := by
  norm_num [Frond.position,Sap.span,Sap.knot,time,outer,tau,Alder.inner,arg]
  ring

theorem time_mem (b : Bool) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    time b x y ∈ Icc (Sap.knot 9) (Sap.knot (9+1)) := by
  cases b <;> norm_num [time,tau,base,Alder.inner,outer,Sap.knot] <;>
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem tests (b : Bool) (hm : m ∈ Icc 2 3) :
    test b (g m b) (Frond.lift (Birch.word m 9)) = true ∧
    test b (realAt m b) (Petal.entries (Petal.re m 9)) = true ∧
    test b (imagAt m b) (Petal.entries (Petal.im m 9)) = true := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm;omega
  rcases he with rfl|rfl <;> cases b
  · exact ⟨g20,u20,v20⟩
  · exact ⟨g21,u21,v21⟩
  · exact ⟨g30,u30,v30⟩
  exact ⟨g31,u31,v31⟩

theorem slope_error (hm : m ∈ Icc 2 3) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    |(g m side).atPoint x y-Maple.slope (Sepal.source m) (site side x y)| ≤ 1/2^78 := by
  have hh := sound (tests side hm).1 hx hy
  rw [← position_eq] at hh
  rw [site_eq]
  have ht := Birch.uniform hm (by decide : 9 < 10) (time_mem side hx hy)
  exact (abs_sub_le _ _ _).trans ((add_le_add hh ht).trans (by norm_num))

theorem vector_error {F : ℝ → ℝ} (hp : Pollen.Profile m F)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖Maple.vector m F (site side x y)-vector m side x y‖ ≤ 1/2^76 := by
  have hu := sound (tests side hp.order).2.1 hx hy
  have hv := sound (tests side hp.order).2.2 hx hy
  rw [← position_eq,abs_sub_comm] at hu hv
  have hh : ‖Petal.vector m 9 (time side x y)-vector m side x y‖ ≤ 1/2^80 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im]
    exact (add_le_add hu hv).trans (by norm_num)
  have ht := Maple.accurate hp (by decide : 9 < 10) (time_mem side hx hy)
  rw [site_eq]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ht hh).trans (by norm_num))

end
end VortexM2.Larch
