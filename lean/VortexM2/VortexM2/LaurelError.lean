import VortexM2.LaurelRegion

open Filter Set
namespace VortexM2.Laurel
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

open Willow (Close same)
variable {O O₀ E S V₀ T₀ X₀ Y₀ D H J K : ℂ} {α β γ δ ε η ρ : ℝ}
variable {q w : State} {r₀ : Region}
theorem front (hp : Parameters q w r₀ X X₀ Y Y₀ O O₀ T T₀)
    (hx : ‖Z‖ ≤ r₀.step) (hd : ‖D‖ ≤ r₀.size) (hj : ‖J‖ ≤ r₀.rate)
    (hc : ‖leading w X₀ Y₀ O₀ T₀ D J‖ ≤ r₀.tol) :
    ‖Z*leading q X Y O T D J‖ ≤ 1/2^59 := by
  have h₂ := same (show ‖(2:ℂ)‖ ≤ 2 by norm_num)
  have h₃ := same (show ‖(3:ℂ)‖ ≤ 3 by norm_num)
  have hi := h₂.mul (same Complex.norm_I.le)
  have ha := (h₂.add hp.field.u).sub (hp.angle.mul hp.t)
  have hb := hp.x.mul ((h₃.mul hp.field.vg).sub (hi.mul hp.field.vu))
  have ht := hp.y.mul hp.t
  have hf := ht.mul (hp.field.g.sub (hi.mul hp.field.u))
  have hg := (hp.x.mul hp.field.sq).add (ht.mul hp.field.v)
  have hh := (same hx).mul ((ha.add ((hb.add hf).mul (same hd))).sub (hg.mul (same hj)))
  have hm := (norm_nonneg _).trans hx
  have he := mul_le_mul hx hc (norm_nonneg _) hm
  rw [← norm_mul] at he
  exact hh.pass he (by cases r₀ <;> norm_num [Region.step,Region.factor,Region.size,Region.rate,
    Region.tol])

theorem back (hp : Parameters q w r₀ X X₀ Y Y₀ O O₀ T T₀)
    (hx : ‖Z‖ ≤ r₀.step) (hd : ‖D‖ ≤ r₀.size)
    (hh : ‖H‖ ≤ 6) (hk : ‖K‖ ≤ 14)
    (hc : ‖trailing w X₀ Y₀ T₀ D H K‖ ≤ 1/2^62) :
    ‖Z*remainder q X Y T T₀ D H K‖ ≤ 1/2^52 := by
  have h₂ := same (show ‖(2:ℂ)‖ ≤ 2 by norm_num)
  have hi := h₂.mul (same Complex.norm_I.le)
  have ha := h₂.add hp.field.u
  have hb := (hp.x.mul hp.field.vg).add ((hp.y.mul hp.t).mul hp.field.g)
  have hj := ((same hh).add (same hk)).add ((hi.mul hp.field.e).mul (same hh))
  have hn := (ha.add (hb.mul (same hd))).sub hj
  have hu : ‖trailing q X Y T D H K‖ ≤ 1/2^61 :=
    hn.pass hc (by cases r₀ <;> norm_num [Region.factor,Region.size])
  rw [remainder,norm_mul]
  have he := (norm_add_le _ _).trans (add_le_add
    (show ‖T*trailing q X Y T D H K‖ ≤ 3*(1/2^61) by
      rw [norm_mul]
      exact mul_le_mul hp.t.exact hu (norm_nonneg _) (by norm_num))
    (show ‖(T-T₀)*(H+K+2*I*q.e*H)‖ ≤ 1/2^75*21 by
      rw [norm_mul]
      exact mul_le_mul hp.t.gap (hj.exact.trans (by norm_num)) (norm_nonneg _) (by norm_num)))
  exact (mul_le_mul hx he (norm_nonneg _) ((norm_nonneg _).trans hx)).trans
    (by cases r₀ <;> norm_num [Region.step])

end
end VortexM2.Laurel
