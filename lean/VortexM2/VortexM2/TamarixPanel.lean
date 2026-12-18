import VortexM2.TamarixSplit
import VortexM2.SorbusRange

open Filter Set
namespace VortexM2.Tamarix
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

open Cassis (Near)
open Sorbus (site)

theorem site_eq (j : ℕ) (x y : ℝ) :
    site y*step (band j) x = Grove.angle (time j x y) := by
  rw [Sorbus.site_eq,Grove.angle,Grove.angle,time,step,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem early (ht : 15 ≤ t) : Acer.band (Grove.angle t) := by
  have hp : (2718/1000:ℝ)^15 ≤ Real.exp 15 := by
    rw [show (15:ℝ) = (15:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
  refine ⟨mul_pos Real.pi_pos (Real.exp_pos _),?_⟩
  rw [Grove.angle,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have h := hp.trans (Real.exp_le_exp.mpr ht)
  linarith only [Real.pi_lt_d2,h]

theorem bound_state (hp : Profile m F M) (hj : j < 8)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (hw : Near (reference m j (time j x y)) w) :
    Bound (oracle m F (time j x y)) w := by
  by_cases h : j < 2
  · have ht : time j x y ∈ Icc (15:ℝ) 78 := by
      interval_cases j <;> norm_num [time,tau,band,Flax.band,Flax.band0,Flax.band1] <;>
        constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
    rw [ref_left h] at hw
    exact prev (Cassis.control hp ⟨(by norm_num : (14:ℝ) ≤ 15).trans ht.1,ht.2⟩ (early ht.1)) hw
  by_cases l : j < 5
  · have ht : time j x y ∈ Icc (9:ℝ) 25 := by
      have : 2 ≤ j := by omega
      interval_cases j <;> norm_num [time,tau,band,Flax.band,Flax.band2,Flax.band3] <;>
        constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
    rw [ref_mid (by omega) l] at hw
    exact curr (control hp ht) hw
  have ht : time j x y ∈ Icc (4:ℝ) 20 := by
    have : 5 ≤ j := by omega
    interval_cases j <;> norm_num [time,tau,band] <;>
      constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  rw [ref_end (by omega)] at hw
  exact curr (Salix.control hp ht) hw

def tilt (m j : ℕ) (x y : ℝ) :=
  Maple.slope (Sepal.source m) (site y*point j x)
def vector (m j : ℕ) (F : ℝ → ℝ) (x y : ℝ) :=
  Maple.vector m F (site y*point j x)

theorem field_ok (hp : Profile m F M) (hj : j < 8)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (hw : Near (reference m j (time j x y)) w) :
    Bound (actual (point j x) (site y/m) (tilt m j x y) (vector m j F x y)) w := by
  have hc := bound_state hp hj hx hy hw
  rw [oracle,Holly.angle,Holly.slope,← site_eq] at hc
  rw [actual,tilt,vector,show (↑(site y/m:ℝ):ℂ)*point j x = ↑(site y*point j x/m:ℝ)
    by push_cast;ring]
  exact hc

end
end VortexM2.Tamarix
