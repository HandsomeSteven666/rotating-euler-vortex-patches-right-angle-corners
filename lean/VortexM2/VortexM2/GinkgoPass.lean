import VortexM2.GinkgoSize

open Filter Set
namespace VortexM2.Ginkgo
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

open Laurel (Success region diff turn theta Xval Yval)
structure Pass (m j : ℕ) (p : Bool) (z : Tile) : Prop where
  size : sized j z = true
  f : check (first m j p z) = true
  g : secondCheck (second m j p z) = true

theorem success {p : Bool} {z : Tile} (hj : j < 8)
    (hc : Pass m j p z) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    Success (region j) (value m j x y) (Xval j x) (Yval j x) (theta m y) (turn m p y)
      (z.d.val x y) (diff j (z.d.val x y) (velocity j z.d x y))
      (z.h.val x y) (velocity j z.h x y) := by
  obtain ⟨hs,hf,hg⟩ := hc
  simp only [sized,check,secondCheck,Bool.and_eq_true] at hs hf hg
  have hd := norm (packed_ok j z.d) hs.1.1.1 hx hy
  have hv := norm (change_ok j z.d) hs.1.1.2 hx hy
  have hj₁ := unscale (j:=j) hv
  have hh := norm (packed_ok j z.h) hs.1.2 hx hy
  have hr := norm (rate32_ok j z.h) hs.2 hx hy
  have hk := unscale (j:=j) hr
  rw [(sizes j).1] at hd
  rw [(sizes j).2] at hj₁
  rw [Int.cast_ofNat] at hh hk
  have hf₁ := bound (first_ok m j p z) hf.1 hf.2 (budget hj).1 hx hy
  have hg₁ := bound (second_ok m j p z) hg.1 hg.2 (budget hj).2 hx hy
  exact ⟨hd,hj₁,hh,hk,hf₁,hg₁⟩

end
end VortexM2.Ginkgo
