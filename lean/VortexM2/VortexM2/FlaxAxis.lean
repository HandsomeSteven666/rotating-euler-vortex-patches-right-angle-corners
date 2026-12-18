import VortexM2.JuniperModels

open Filter Set
namespace VortexM2.Flax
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

structure Range where
  mid : ℤ
  span : ℤ
  digits : ℕ

def tau (q : Range) (x : ℝ) := (q.mid+q.span*x)/32
def coord (q : Range) (t : ℝ) := (32*t-q.mid)/q.span
def lo (q : Range) := tau q (-1)
def hi (q : Range) := tau q 1
def step (q : Range) (x : ℝ) := Real.exp (tau q x)
def time (q : Range) (x y : ℝ) := Alder.outer y-tau q x
def site (q : Range) (x y : ℝ) := Willow.phase y*step q x

structure Box (q : Range) : Prop where
  span : 16 ≤ (q.span:ℝ)
  lower : -39 ≤ lo q
  upper : hi q ≤ 0

variable {q : Range}

theorem Box.pos (h : Box q) : 0 < (q.span:ℝ) := by linarith only [h.span]

theorem Box.inverse (h : Box q) (t : ℝ) : tau q (coord q t) = t := by
  rw [tau,coord,mul_div_cancel₀ _ h.pos.ne']
  ring

theorem Box.coordinate (h : Box q) (x : ℝ) : coord q (tau q x) = x := by
  rw [coord,tau]
  have hn := h.pos
  field_simp

theorem Box.monotone (h : Box q) : Monotone (tau q) :=
  fun _ _ hh => div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh h.pos.le)) (by norm_num)

theorem Box.inside (h : Box q) (ht : t ∈ Icc (lo q) (hi q)) :
    coord q t ∈ Icc (-1:ℝ) 1 := by
  have hl := ht.1
  have hu := ht.2
  rw [lo,tau] at hl
  rw [hi,tau] at hu
  rw [coord]
  exact ⟨(le_div_iff₀ h.pos).mpr (by linarith only [hl]),
    (div_le_iff₀ h.pos).mpr (by linarith only [hu])⟩

theorem Box.interval (h : Box q) (hx : x ∈ Icc (-1:ℝ) 1) :
    tau q x ∈ Icc (lo q) (hi q) := ⟨h.monotone hx.1,h.monotone hx.2⟩

theorem Box.time (h : Box q) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    Flax.time q x y ∈ Icc (64:ℝ) 192 := by
  have ht := h.interval hx
  rw [Flax.time,Alder.outer]
  constructor <;> linarith only [h.lower,h.upper,ht.1,ht.2,hy.1,hy.2]

theorem site_eq (q : Range) (x y : ℝ) : site q x y = Grove.angle (time q x y) := by
  rw [site,Willow.phase,Limit.angle,Grove.angle,time,step,mul_assoc,← Real.exp_add]
  congr 2
  ring

end
end VortexM2.Flax
