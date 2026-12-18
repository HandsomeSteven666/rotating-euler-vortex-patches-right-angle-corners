import VortexM2.AcerForm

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

def extra (m : ℕ) (F : ℝ → ℝ) (d x : ℝ) :=
  ∑ j ∈ Finset.range (m-1), predicted m (j+1) F d x

theorem deficit (hp : Profile m F M) (hd : tiny d) (hx : x ∈ Icc start 96) :
    |ray m F d x-main m F d x-extra m F d x| ≤ 24/10^16 := by
  have hm := hp.order
  have hs : m-1+1 = m := Nat.sub_add_cancel (le_trans (by decide) hm.1)
  change |(∑ k ∈ Finset.range m, pieceAt m F d k x)-pieceAt m F d 0 x-extra m F d x| ≤ _
  conv => lhs;arg 1;lhs;lhs;arg 1;rw [← hs]
  rw [Finset.sum_range_succ',add_sub_cancel_right,extra,← Finset.sum_sub_distrib]
  have hh (j : ℕ) (hj : j ∈ Finset.range (m-1)) :
      |pieceAt m F d (j+1) x-predicted m (j+1) F d x| ≤ 12/10^16 := by
    rw [Finset.mem_range] at hj
    exact one hp hd hx ⟨by omega,by omega⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hh).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hv : ((m-1:ℕ):ℝ) ≤ 2 := by exact_mod_cast (show m-1 ≤ 2 by have := hm.2;omega)
  linarith only [hv]

theorem affine (e x : ℝ) (ω U : ℂ) :
    approx e (e*x) ω U = approx e (e*0) ω U+(x:ℂ)*(approx e (e*1) ω U-approx e (e*0) ω U) := by
  unfold approx line
  push_cast
  ring

theorem straight (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) :
    predicted m k F d x = predicted m k F d 0+
      x*(predicted m k F d 1-predicted m k F d 0) := by
  unfold predicted
  rw [affine _ x,Complex.add_re,Complex.re_ofReal_mul,Complex.sub_re]

theorem direct (m : ℕ) (F : ℝ → ℝ) (d x : ℝ) :
    extra m F d x = extra m F d 0+x*(extra m F d 1-extra m F d 0) := by
  unfold extra
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => straight _ _ _ _ _

end
end VortexM2.Acer
