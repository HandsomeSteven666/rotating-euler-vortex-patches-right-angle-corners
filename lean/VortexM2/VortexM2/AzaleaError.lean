import VortexM2.AzaleaMoment

open Filter Set
namespace VortexM2.Azalea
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

open Willow (Close)

theorem term_estimate {B C D E : ℝ} (h : Close Z W 2 (1/2^74))
    (hb : Close (↑B) (↑C) 200 (1/2^50)) (hd : Close (↑D) (↑E) 200 (1/2^50))
    (ha : |a| ≤ 60) (hc : |b| ≤ 60) :
    |Z.re*(a*B+b*D)-W.re*(a*C+b*E)| ≤ 3/10^13 := by
  have h₁ := Willow.same (show ‖(a:ℂ)‖ ≤ 60 by simpa using ha)
  have h₂ := Willow.same (show ‖(b:ℂ)‖ ≤ 60 by simpa using hc)
  have he := (h.mul ((h₁.mul hb).add (h₂.mul hd))).gap
  have ht := (Complex.abs_re_le_norm _).trans he
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add,
    Complex.sub_re,Complex.re_mul_ofReal,Complex.re_mul_ofReal] at ht
  exact ht.trans (by norm_num)

theorem adj_error (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Sorbus.correction m F y-adj m y| ≤ 5/10^14 := by
  have he (n : ℕ) (hn : n ≤ 4) (a b : ℝ) (ha : |a| ≤ 60) (hb : |b| ≤ 60) :=
    abs_le.mp (term_estimate (strand_ok hp hy (n+1))
      (term_ok hp.order hy (show n ≤ 5 by omega))
      (term_ok hp.order hy (show n+1 ≤ 5 by omega)) ha hb)
  have h₁ := he 0 (by decide) (-30) 60 (by norm_num) (by norm_num)
  have h₂ := he 1 (by decide) (-40) (-20) (by norm_num) (by norm_num)
  have h₃ := he 2 (by decide) 15 10 (by norm_num) (by norm_num)
  have h₄ := he 3 (by decide) (-8) (-6) (by norm_num) (by norm_num)
  have h₅ := he 4 (by decide) 5 4 (by norm_num) (by norm_num)
  have h := correction_eq m F y
  norm_num only [Nat.reduceAdd] at h₁ h₂ h₃ h₄ h₅
  rw [pieces] at h
  rw [adj,pieces,abs_le]
  constructor <;> linarith only [h,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2]

end
end VortexM2.Azalea
