import VortexM2.WillowReduce

open Filter Set
namespace VortexM2.Willow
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

def Local (m : ℕ) (p : Bool) (x y : ℝ) (D C dD dC : ℂ) :=
  let X := (Stem.poly digits x:ℂ)
  let V := Alder.vector m x y
  let T := shiftAt m p y
  let G := factor m x y
  ‖D‖ ≤ 4 ∧ ‖C‖ ≤ 64 ∧ ‖dD‖ ≤ 16 ∧
    ‖first X V T G D dD‖ ≤ 1/2^62 ∧ ‖second X V T G D dC‖ ≤ 1/2^53

def Works (m : ℕ) (y : ℝ) (w : Packet) :=
  ∀ x ∈ Icc (-1:ℝ) 1, ∀ p,
    let τ := Alder.inner x
    let v := w 0 p
    ∃ dD dC, HasDerivAt v.p dD τ ∧ HasDerivAt v.q dC τ ∧
      Local m p x y (v.p τ) (v.q τ) dD dC

theorem phase_eq (y : ℝ) : phase y = Limit.angle (place 9 y) := by
  rw [phase,show place 9 y = 78+(128-78)*((y+1)/2) from rfl,Alder.outer]
  congr 1
  ring

theorem piece {w : Packet} (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hw : Works m y w) :
    Oak.Piece m F (Limit.angle (place 9 y)) 1 (Real.exp 1) w := by
  rw [← phase_eq]
  intro s hs p
  have hn : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
  let x := 2*Real.log s-1
  have hx : x ∈ Icc (-1:ℝ) 1 := by
    unfold x
    constructor
    · linarith only [Real.log_nonneg hs.1]
    linarith only [(Real.log_le_iff_le_exp hn).mpr hs.2]
  have he : s = step x := by
    rw [step,Alder.inner,show (1+x)/2 = Real.log s by unfold x;ring,Real.exp_log hn]
  obtain ⟨dD,dC,hD,hC,hv,hu,hd,hf,hg⟩ := hw x hx p
  have hi := inputs hp hx hy p
  rw [he]
  simp only [Oak.Check,step,Real.log_exp]
  exact ⟨dD,dC,hD,hC,front hi hv hd hf,back hi hv hu hg⟩

theorem chain {w : Packet} (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hw : Works m y w) :
    Oak.Chain m F (Limit.angle (place 9 y)) 1 (Real.exp 1) w w 0
      (Oak.loss 1 (Real.exp 1) Oak.tolerance) :=
  Oak.single hp (Elm.later (by decide : 8 ≤ 9) hy) (by norm_num [Lime.start])
    (by linarith only [Real.exp_one_gt_d9]) (by linarith only [Real.exp_one_lt_d9])
    (piece hp hy hw)

end
end VortexM2.Willow
