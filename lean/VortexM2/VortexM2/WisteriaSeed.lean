import VortexM2.WisteriaError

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


def orient (m : ℕ) (z : ℂ) := if m = 2 then z else -z

theorem zeroth (hp : Profile m F M) (hs : s ∈ Ioc 0 Real.pi) :
    moments m F s 0 = orient m (Ulmus.powerSum m F s 0) := by
  rw [moments,pow_zero,mul_one,Maple.zero_direction,orient]
  obtain ⟨_,_⟩ := hp.order
  interval_cases m
  · rw [if_pos rfl,Ulmus.two_start,Nat.cast_ofNat]
    rfl
  rw [if_neg (by decide : ¬ (3:ℕ) = 2),(Cotinus.three hp hs).1,neg_neg,Nat.cast_ofNat]
  rfl

theorem seed (hp : Profile m F M) (hs : s ∈ Ioc 0 Real.pi) (hi : i < 9)
    (ht : Sap.time s ∈ Icc (knot i) (knot (i+1))) :
    ‖moments m F s 0-orient m (Laburnum.valueB m i (position i (Sap.time s)) 0)‖ ≤ 1/2^64 := by
  have hh := Laburnum.passed hp.order hi
  simp only [Laburnum.check,Bool.and_eq_true] at hh
  have hu := Cotinus.input hp hs (Laburnum.close hp hs hi ht hh.1.1)
  have hv := Laburnum.residual hp.order hi (Frond.position_mem ht)
  have he := (Cotinus.zero_error hu (Cotinus.laws hp hs) hv).trans
    (by norm_num : (1024:ℝ)*(1/2^74) ≤ 1/2^64)
  rw [zeroth hp hs,orient,orient]
  split
  · exact he
  rw [neg_sub_neg,norm_sub_rev]
  exact he

theorem certify (hp : Profile m F M) (h : Band d x) (hi : i < 9)
    (ht : Sap.time (d*x) ∈ Icc (knot i) (knot (i+1)))
    (h₀ : B₁ 0 = orient m (Laburnum.valueB m i (position i (Sap.time (d*x))) 0))
    (hr : Residual (Petal.vector m i (Sap.time (d*x))) B₁) :
    |main m F d x-(mix (d/m) (vector m F d) (scaled x B₁)).re| ≤ 13/10^18 := by
  have hc := (Aspen.accurate hp h.phase.1 (i:=i) (Or.inl ⟨by omega,ht⟩)).vector
  rw [Aspen.vectorAt,if_pos (show i < 10 by omega)] at hc
  exact accuracy hp h (stable hp.order.1 h.phase hc hr (by rw [h₀];exact seed hp h.phase hi ht))

end
end VortexM2.Wisteria
