import VortexM2.HazelResidual

open Set hiding prod
namespace VortexM2.Hazel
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

variable {tile : Tile} {p₀ : Bool} {T V G D H dH : ℂ}

def adjust (x : ℝ) (T H : ℂ) := (-(x:ℂ))*T*H

theorem adjust_bound (hx : Willow.Close x X 3 (1/2^102)) (ht : ‖T‖ ≤ 3)
    (hh : ‖H‖ ≤ 4) : ‖adjust x T H‖ ≤ 64 := by
  rw [adjust,norm_mul,norm_mul,norm_neg]
  exact (mul_le_mul (mul_le_mul hx.exact ht (norm_nonneg _) (by norm_num)) hh
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem recover (hx : Willow.Close x X 3 (1/2^102)) (ht : ‖T‖ ≤ 3)
    (hh : ‖H‖ ≤ 4) (hd : ‖dH‖ ≤ 16)
    (hr : ‖reduced X V T G D H dH‖ ≤ 1/2^62) :
    ‖Willow.second X V T G D (adjust x T (H+dH))‖ ≤ 1/2^53 := by
  rw [show Willow.second X V T G D (adjust x T (H+dH)) =
      (-X)*T*reduced X V T G D H dH+((x:ℂ)-X)*T*(H+dH) by
    simp only [Willow.second,reduced,adjust];ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_neg]
  have h₁ := mul_le_mul (mul_le_mul hx.approx ht (norm_nonneg _) (by norm_num)) hr
    (norm_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (mul_le_mul hx.gap ht (norm_nonneg _) (by norm_num))
    ((norm_add_le _ _).trans (add_le_add hh hd)) (norm_nonneg _) (by norm_num)
  exact (add_le_add h₁ h₂).trans (by norm_num)

def witness (z : Tile) (y : ℝ) (T : ℂ) : Clover.Witness :=
  ⟨fun t => z.d.val (coord t) y,
   fun t => adjust (Real.exp t) T (z.h.val (coord t) y)⟩

theorem adjust_deriv (z : Tile) (t y : ℝ) (T : ℂ) :
    HasDerivAt (witness z y T).q
      (adjust (Real.exp t) T (z.h.val (coord t) y+z.h.grad (coord t) y)) t := by
  have hf := (((Real.hasDerivAt_exp t).ofReal_comp.neg).mul_const T).mul (z.h.derive t y)
  convert hf using 1
  rw [adjust,mul_add]

structure Pass (m : ℕ) (p : Bool) (z : Tile) : Prop where
  d : valid z.d = true
  h : valid z.h = true
  f : check (first m p z) = true
  g : check (second m p z) = true

theorem sound {F : ℝ → ℝ} {M : ℝ} (hp : Aspen.Profile m F M) (hc : Pass m p₀ tile)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    let τ := Alder.inner x
    let v := witness tile y (Willow.shiftAt m p₀ y)
    ∃ dD dC, HasDerivAt v.p dD τ ∧ HasDerivAt v.q dC τ ∧
      Willow.Local m p₀ x y (v.p τ) (v.q τ) dD dC := by
  have hi := Willow.inputs hp hx hy p₀
  have hD := norm hc.d hx hy
  have hH := norm hc.h hx hy
  have hf := (first_ok hp.order p₀ hc.d).small hc.f hx hy
  have hg := (second_ok hp.order p₀ hc.d hc.h).small hc.g hx hy
  refine ⟨_,_,tile.d.derive (Alder.inner x) y,adjust_deriv _ _ _ _,?_⟩
  simp only [witness,show coord (Alder.inner x) = x by rw [coord,Alder.inner];ring]
  exact ⟨hD.1,adjust_bound hi.step hi.offset.approx hH.1,hD.2,hf,
    recover hi.step hi.offset.approx hH.1 hH.2 hg⟩

end
end VortexM2.Hazel
