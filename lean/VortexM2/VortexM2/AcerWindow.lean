import VortexM2.AcerReal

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

def charge (m : ℕ) (e : ℝ) (U : ℂ) :=
  (96-start)*value m e (e*((start+96)/2)) U

theorem corrected (hm : m ∈ Icc 2 3) (F : ℝ → ℝ) (d : ℝ) :
    correction m F d = charge m (d/m) (Maple.vector m F d) := by
  rw [correction,charge,collapse hm]

theorem remaining (hp : Profile m F M) (hd : tiny d) :
    Track (fun x => ray m F d x-main m F d x) start 96
      (charge m (d/m) (Maple.vector m F d)) (231/10^15) := by
  have hv : Track (fun x => ray m F d x-main m F d x) start 96
      (primitive m F d 96-primitive m F d start) (24/10^16*(96-start)) := by
    apply Track.step _ (by norm_num [Lime.start])
    exact fun x hx => ⟨_,derivative m F d x,deficit hp hd hx⟩
  rw [difference,collapse hp.order] at hv
  apply hv.round
  rw [charge,sub_self,abs_zero]
  norm_num [Lime.start]

theorem two_other (hy : y ∈ Icc (-1:ℝ) 1) :
    let d := Limit.angle (place 7 y)
    Track (fun x => ray 2 initialNewtonProfile d x-main 2 initialNewtonProfile d x) start 96
      (charge 2 (d/2) (Maple.vector 2 initialNewtonProfile d)) (231/10^15) := by
  simpa using remaining Aspen.two (later (by decide : 7 ≤ 7) hy)

theorem three_other (hy : y ∈ Icc (-1:ℝ) 1) :
    let d := Limit.angle (place 7 y)
    Track (fun x => ray 3 Solo.F d x-main 3 Solo.F d x) start 96
      (charge 3 (d/3) (Maple.vector 3 Solo.F d)) (231/10^15) := by
  simpa using remaining Aspen.three (later (by decide : 7 ≤ 7) hy)

theorem finish (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (ht : Track (main m F (Limit.angle (place 7 y))) start 96 s (55/10^14))
    (hc : let d := Limit.angle (place 7 y)
          |s+charge m (d/m) (Maple.vector m F d)-table m 7 y| ≤ 9/10^15) :
    let d := Limit.angle (place 7 y)
    Track (ray m F d) start (ceiling d) (table m 7 y) (79/10^14) := by
  apply transfer hp (later (by decide : 7 ≤ 7) hy) ht
  rw [corrected hp.order]
  exact hc

end
end VortexM2.Acer
