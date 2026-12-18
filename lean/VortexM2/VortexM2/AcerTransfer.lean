import VortexM2.AcerAdd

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

def correction (m : ℕ) (F : ℝ → ℝ) (d : ℝ) :=
  (96-start)*extra m F d ((start+96)/2)

theorem transfer (hp : Profile m F M) (hd : tiny d)
    (ht : Track (main m F d) start 96 s (55/10^14))
    (hc : |s+correction m F d-y| ≤ 9/10^15) :
    Track (ray m F d) start (ceiling d) y (79/10^14) := by
  rw [hd.ceiling_eq]
  have h := attach (P:=primitive m F d) (G:=ray m F d) (δ:=24/10^16) ht
    (fun x hx => ⟨_,derivative m F d x,deficit hp hd hx⟩)
  rw [difference] at h
  apply h.round
  unfold correction at hc
  rw [Lime.start] at hc ⊢
  linarith only [hc]

def Seventh (m : ℕ) (F : ℝ → ℝ) :=
  ∀ y ∈ Icc (-1:ℝ) 1,
    let d := Limit.angle (place 7 y)
    Track (main m F d) start 96 (table m 7 y-correction m F d) (55/10^14)

theorem seventh (hp : Profile m F M) (h : Seventh m F) (hy : y ∈ Icc (-1:ℝ) 1) :
    let d := Limit.angle (place 7 y)
    Track (ray m F d) start (ceiling d) (table m 7 y) (79/10^14) :=
  transfer hp (later (by decide : 7 ≤ 7) hy) (h y hy)
    (by rw [sub_add_cancel,sub_self,abs_zero];norm_num)

end
end VortexM2.Acer
