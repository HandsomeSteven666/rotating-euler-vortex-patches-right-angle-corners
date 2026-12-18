import VortexM2.CotinusModel

open Filter Set
namespace VortexM2.Cotinus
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
open Ulmus (amplitude powerSum)
open Acer (quotient moment)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}

def mix (e : ℝ) (U : ℂ) (B : ℕ → ℂ) :=
  term e (-Maple.pick false U) B + term e (-Maple.pick true U) B

theorem add_term (e : ℝ) (T : ℂ) (B A : ℕ → ℂ) :
    term e T B+term e T A = term e T (fun n => B n+A n) := by
  unfold term
  rw [add_add_add_comm,← Finset.sum_add_distrib]
  refine congrArg₂ (·+·) (by ring) (Finset.sum_congr rfl ?_)
  intro i _
  unfold weight
  ring

theorem plus (e : ℝ) (U : ℂ) (B A : ℕ → ℂ) :
    mix e U B+mix e U A = mix e U (fun n => B n+A n) := by
  rw [mix,mix,mix,add_add_add_comm,add_term,add_term]

theorem expand (e : ℝ) (U C Q : ℂ) :
    branch e C (-Maple.pick false U) Q + branch e C (-Maple.pick true U) Q =
      mix e U (fun n => C^2*Q^n) := rfl

def predicted (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) :=
  (mix (d/m) (Maple.vector m F d) (amplitude m k F (d*x))).re

theorem one (hp : Profile m F M) (hd : window d) (hx : x ∈ Icc start 96)
    (hk : k ∈ Ico 1 m) :
    |pieceAt m F d k x-predicted m k F d x| ≤ 2/10^19 := by
  have he := Elm.split_pair (model hp hd hx hk false) (model hp hd hx hk true)
  rw [shift,shift,expand] at he
  exact he.trans (by norm_num)

def extra (m : ℕ) (F : ℝ → ℝ) (d x : ℝ) :=
  ∑ j ∈ Finset.range (m-1), predicted m (j+1) F d x

theorem deficit (hp : Profile m F M) (hd : window d) (hx : x ∈ Icc start 96) :
    |ray m F d x-main m F d x-extra m F d x| ≤ 4/10^19 := by
  have hm := hp.order
  have hs : m-1+1 = m := Nat.sub_add_cancel (le_trans (by decide) hm.1)
  change |(∑ k ∈ Finset.range m, pieceAt m F d k x)-pieceAt m F d 0 x-extra m F d x| ≤ _
  conv => lhs;arg 1;lhs;lhs;arg 1;rw [← hs]
  rw [Finset.sum_range_succ',add_sub_cancel_right,extra,← Finset.sum_sub_distrib]
  have hh (j : ℕ) (hj : j ∈ Finset.range (m-1)) :
      |pieceAt m F d (j+1) x-predicted m (j+1) F d x| ≤ 2/10^19 := by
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
      (mix (d/m) (Maple.vector m F d) (powerSum m F (d*x))).re| ≤ 4/10^19 := by
  rw [← collapse hp.order]
  exact deficit hp hd hx

end
end VortexM2.Cotinus
