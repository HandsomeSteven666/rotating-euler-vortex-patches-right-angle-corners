import VortexM2.HollyTests

open Filter Set
namespace VortexM2.Holly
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

def loc (t : ℝ) := (t-80)/64
def atTime (w : ℕ) (t : ℝ) := Petal.poly w (loc t)
def vector (m : ℕ) (t : ℝ) : ℂ := ⟨atTime (re m) t,atTime (im m) t⟩

theorem chart (hi : i ∈ Icc 8 9) (t : ℝ) : arg (mid i) (span i) (position i t) = loc t := by
  obtain ⟨_,_⟩ := hi
  interval_cases i <;> norm_num [arg,mid,span,position,Sap.span,knot,loc] <;> ring

theorem approx {w : ℕ} (hi : i ∈ Icc 8 9) (ht : t ∈ Icc (knot i) (knot (i+1)))
    (hc : fits i w A = true) :
    |atTime w t-Calyx.value A 120 (position i t)| ≤ 1/2^90 := by
  unfold fits at hc
  have hh := sound hc (Frond.position_mem ht)
  rw [chart hi,Int.cast_one,one_mul] at hh
  exact hh

structure Fit (m : ℕ) (F : ℝ → ℝ) (t : ℝ) : Prop where
  angle : |atTime frequency t-Grove.angle t| ≤ 1/2^89
  slope : |atTime (grad m) t-Maple.slope (Sepal.source m) (Grove.angle t)| ≤ 1/2^78
  motion : ‖Maple.vector m F (Grove.angle t)-vector m t‖ ≤ 1/2^76

theorem local_fit (hp : Profile m F M) (hi : i ∈ Icc 8 9)
    (ht : t ∈ Icc (knot i) (knot (i+1))) : Fit m F t := by
  have hl : i < 10 := Nat.lt_succ_of_le hi.2
  obtain ⟨hc,hf⟩ := passed hp.order hi
  simp only [test,Bool.and_eq_true] at hc
  have ha := approx hi ht hf
  have hg := approx hi ht hc.2
  have hr := approx hi ht hc.1.1
  have hj := approx hi ht hc.1.2
  have hv : ‖Petal.vector m i t-vector m t‖ ≤ 1/2^89 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im,abs_sub_comm,abs_sub_comm (Petal.vector m i t).im]
    exact (add_le_add hr hj).trans (by norm_num)
  exact ⟨(abs_sub_le _ _ _).trans ((add_le_add ha (Stem.frequency_bound hl ht)).trans (by norm_num)),
    (abs_sub_le _ _ _).trans ((add_le_add hg (Birch.uniform hp.order hl ht)).trans (by norm_num)),
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (Maple.accurate hp.near hl ht) hv).trans (by norm_num))⟩

theorem fit (hp : Profile m F M) (ht : t ∈ Icc (32:ℝ) 128) : Fit m F t := by
  rcases le_total t 64 with h|h
  · apply local_fit hp (by decide : 8 ∈ Icc (8:ℕ) 9)
    norm_num [knot]
    exact ⟨ht.1,h⟩
  apply local_fit hp (by decide : 9 ∈ Icc (8:ℕ) 9)
  norm_num [knot]
  exact ⟨h,ht.2⟩

end
end VortexM2.Holly
