import VortexM2.CassisSplit

open Filter Set
namespace VortexM2.Cassis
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
open Laurel (State state)
variable {w q : State} {α β γ δ ε η μ : ℝ} {O O₀ E S V₀ T₀ X₀ Y₀ D H J K N P : ℂ}

open Laurel (point band actual oracle)
open Flax (tau Range step lo hi)
def outer (y : ℝ) := 29+10*y
def phase (y : ℝ) := Limit.angle (1+outer y)
def time (p : Range) (x y : ℝ) := outer y-tau p x

theorem phase_eq (y : ℝ) : phase y = Limit.angle (place 7 y) := by
  rw [phase,show place 7 y = 20+(40-20)*((y+1)/2) from rfl,outer]
  congr 1
  ring

theorem site_eq (j : ℕ) (x y : ℝ) :
    phase y*step (band j) x = Grove.angle (time (band j) x y) := by
  rw [phase,Limit.angle,Grove.angle,time,step,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem outer_eq (y : ℝ) : phase y = Grove.angle (outer y) := by
  rw [phase,Limit.angle,Grove.angle]
  congr 2
  ring

theorem mem (j : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    time (band j) x y ∈ Icc (14:ℝ) 78 := by
  obtain ⟨_,hl,hr⟩ := Laurel.limits j
  rw [lo,tau] at hl
  rw [hi,tau] at hr
  rw [time,outer,tau]
  constructor <;> linarith only [hy.1,hy.2,hl,hr,mul_le_mul_of_nonneg_left hx.1 (Laurel.pos j).le,
    mul_le_mul_of_nonneg_left hx.2 (Laurel.pos j).le]

theorem outer_mem (hy : y ∈ Icc (-1:ℝ) 1) : outer y ∈ Icc (14:ℝ) 78 := by
  rw [outer]
  constructor <;> linarith only [hy.1,hy.2]

theorem small (hy : y ∈ Icc (-1:ℝ) 1) : Acer.tiny (phase y) := by
  rw [phase_eq]
  exact Acer.later (by decide : 7 ≤ 7) hy

def tilt (m j : ℕ) (x y : ℝ) :=
  Maple.slope (Sepal.source m) (phase y*point j x)
def vector (m j : ℕ) (F : ℝ → ℝ) (x y : ℝ) :=
  Maple.vector m F (phase y*point j x)

theorem field_ok (hp : Profile m F M) (j : ℕ)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (ha : point j x ≤ 96) (hw : Near (ideal m (time (band j) x y)) w) :
    Bound (actual (point j x) (phase y/m) (tilt m j x y) (vector m j F x y)) w := by
  have hb : Acer.band (Grove.angle (time (band j) x y)) := by
    rw [← site_eq]
    exact ⟨mul_pos (small hy).1 (Real.exp_pos _),
      (mul_le_mul (small hy).2 ha (Real.exp_pos _).le (by norm_num)).trans (by norm_num)⟩
  have hc := bound hp (mem j hx hy) hb hw
  rw [oracle,Holly.angle,Holly.slope,← site_eq] at hc
  rw [actual,tilt,vector,show (↑(phase y/m:ℝ):ℂ)*point j x = ↑(phase y*point j x/m:ℝ)
    by push_cast;ring]
  exact hc

end
end VortexM2.Cassis
