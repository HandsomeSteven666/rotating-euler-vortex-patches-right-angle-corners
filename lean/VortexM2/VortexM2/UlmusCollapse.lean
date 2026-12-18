import VortexM2.UlmusThird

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
open Acer (quotient moment)

/-- The five real coefficients multiply functions of the inner angle only. -/
def mix (e : ℝ) (U : ℂ) (B : ℕ → ℂ) :=
  (e:ℂ)*moment 2 U*(B 1-B 0/2)-
    (e:ℂ)^2*moment 3 U*((2*B 1+B 2)/3)+
    (e:ℂ)^3*moment 4 U*(B 2/4+B 3/6)-
    (e:ℂ)^4*moment 5 U*(2*B 3/15+B 4/10)+
    (e:ℂ)^5*moment 6 U*(B 4/12+B 5/15)

theorem plus (e : ℝ) (U : ℂ) (B A : ℕ → ℂ) :
    mix e U B+mix e U A = mix e U (fun n => B n+A n) := by
  unfold mix
  ring

theorem expand (e : ℝ) (U C Q : ℂ) :
    branch e C (-Maple.pick false U) Q + branch e C (-Maple.pick true U) Q =
      mix e U (fun n => C^2*Q^n) := by
  unfold mix moment branch second third fourth fifth sixth
  ring

def predicted (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) :=
  (mix (d/m) (Maple.vector m F d) (amplitude m k F (d*x))).re

theorem one (hp : Profile m F M) (hd : window d) (hx : x ∈ Icc start 96)
    (hk : k ∈ Ico 1 m) :
    |pieceAt m F d k x-predicted m k F d x| ≤ 12/10^19 := by
  have he := Elm.split_pair (model hp hd hx hk false) (model hp hd hx hk true)
  rw [shift,shift,expand] at he
  exact he.trans (by norm_num)

def extra (m : ℕ) (F : ℝ → ℝ) (d x : ℝ) :=
  ∑ j ∈ Finset.range (m-1), predicted m (j+1) F d x

theorem deficit (hp : Profile m F M) (hd : window d) (hx : x ∈ Icc start 96) :
    |ray m F d x-main m F d x-extra m F d x| ≤ 24/10^19 := by
  have hm := hp.order
  have hs : m-1+1 = m := Nat.sub_add_cancel (le_trans (by decide) hm.1)
  change |(∑ k ∈ Finset.range m, pieceAt m F d k x)-pieceAt m F d 0 x-extra m F d x| ≤ _
  conv => lhs;arg 1;lhs;lhs;arg 1;rw [← hs]
  rw [Finset.sum_range_succ',add_sub_cancel_right,extra,← Finset.sum_sub_distrib]
  have hh (j : ℕ) (hj : j ∈ Finset.range (m-1)) :
      |pieceAt m F d (j+1) x-predicted m (j+1) F d x| ≤ 12/10^19 := by
    rw [Finset.mem_range] at hj
    exact one hp hd hx ⟨by omega,by omega⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hh).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hv : ((m-1:ℕ):ℝ) ≤ 2 := by exact_mod_cast (show m-1 ≤ 2 by have := hm.2;omega)
  linarith only [hv]


theorem collapse (hm : m ∈ Icc 2 3) (F : ℝ → ℝ) (d x : ℝ) :
    extra m F d x = (mix (d/m) (Maple.vector m F d) (powerSum m F (d*x))).re := by
  obtain ⟨_,_⟩ := hm
  interval_cases m
  · simp only [extra,show 2-1 = (1:ℕ) by decide,Finset.sum_range_succ,Finset.sum_range_zero,
      zero_add,predicted]
    rw [show powerSum 2 F (d*x) = amplitude 2 1 F (d*x) from funext fun n => if_pos rfl]
  simp only [extra,show 3-1 = (2:ℕ) by decide,Finset.sum_range_succ,Finset.sum_range_zero,
    zero_add,predicted,← Complex.add_re,plus]
  rw [show powerSum 3 F (d*x) = (fun n => amplitude 3 1 F (d*x) n + amplitude 3 2 F (d*x) n)
    from funext fun n => if_neg (by decide : ¬(3:ℕ) = 2)]

theorem pointwise (hp : Profile m F M) (hd : window d) (hx : x ∈ Icc start 96) :
    |ray m F d x-main m F d x-
      (mix (d/m) (Maple.vector m F d) (powerSum m F (d*x))).re| ≤ 24/10^19 := by
  rw [← collapse hp.order]
  exact deficit hp hd hx

end
end VortexM2.Ulmus
