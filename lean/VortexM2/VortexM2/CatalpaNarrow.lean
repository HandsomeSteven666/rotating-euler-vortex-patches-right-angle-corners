import VortexM2.MagnoliaPiece
import VortexM2.HemlockHeight

open Filter Set
namespace VortexM2.Catalpa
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

open Laurel (row atY)
open Density (mass)
open Cassis (base phase outer column)
open Hemlock (sum_bound)
def delta (w : ℕ) := Wall.add [2^110] (row w)
def light (q : Laurel.Column) := decide (25*(mass (delta q.r)+mass (delta q.i)) ≤ 2*2^110)

theorem checked (hm : m ∈ Icc 2 3) : light (column m) = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> decide +kernel

theorem offset (w : ℕ) (hy : y ∈ Icc (-1:ℝ) 1) :
    |atY w y+1| ≤ (mass (delta w):ℝ)/2^110 := by
  have he : (terms 0 (delta w)).eval y = (terms 0 (row w)).eval y+2^110 := by
    unfold delta
    cases row w <;> simp [Wall.add,terms,Polynomial.Chebyshev.T_zero] <;> ring
  have hh := sum_bound hy (delta w) 0
  rw [he] at hh
  rw [atY,Calyx.value,abs_le]
  rw [abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

def narrow (d : ℝ) := d ∈ Ioc 0 (Grove.angle 19)

theorem narrow.small (hd : narrow d) : Acer.tiny d := by
  refine ⟨hd.1,hd.2.trans ?_⟩
  have h := (Acer.small (show 20 ≤ (20:ℝ) by norm_num)).2
  simpa [Grove.angle,Limit.angle,show (1:ℝ)-20 = -19 by norm_num] using h

theorem window (hy : y ∈ Icc (-1:ℝ) 1) : narrow (Cassis.phase y) := by
  refine ⟨(Cassis.small hy).1,?_⟩
  rw [Cassis.outer_eq,Grove.angle,Grove.angle]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  rw [Real.exp_le_exp,outer]
  linarith only [hy.1]

set_option maxHeartbeats 1000000 in
theorem vector7 (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖Maple.vector m F (Cassis.phase y)-Aspen.linear 1‖ ≤ 1/12 := by
  have hv := checked hp.order
  rw [light,decide_eq_true_eq] at hv
  have hm' : 25*((mass (delta (column m).r):ℝ)+mass (delta (column m).i)) ≤ 2*2^110 := by
    exact_mod_cast hv
  have hd : ‖base m y-Aspen.linear 1‖ ≤ 2/25 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    norm_num [Complex.sub_re,Complex.sub_im,Aspen.linear,base]
    exact (add_le_add (offset _ hy) (offset _ hy)).trans (by linarith only [hm'])
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (Cassis.direction hp hy) hd).trans (by norm_num))

theorem vector (hp : Profile m F M) (hd : narrow d) :
    ‖Maple.vector m F d-Aspen.linear 1‖ ≤ 1/12 := by
  have h := hd.2
  rw [← Grove.recover hd.1,Grove.angle,Grove.angle] at h
  have h19 := Real.exp_le_exp.mp (le_of_mul_le_mul_left h Real.pi_pos)
  rcases le_total (Sap.time d) 39 with hu|hu
  · have hy : (Sap.time d-29)/10 ∈ Icc (-1:ℝ) 1 := by
      constructor <;> linarith only [hu,h19]
    have hh := vector7 hp hy
    rw [Cassis.outer_eq,outer,show 29+10*((Sap.time d-29)/10) = Sap.time d by ring,
      Grove.recover hd.1] at hh
    exact hh
  apply Fir.vector hp
  have ha := Elm.small (show 40 ≤ 1+Sap.time d by linarith only [hu])
  rw [show Limit.angle (1+Sap.time d) = d by
    rw [Limit.angle,show 1-(1+Sap.time d) = -Sap.time d by ring]
    exact Grove.recover hd.1] at ha
  exact ha

end
end VortexM2.Catalpa
