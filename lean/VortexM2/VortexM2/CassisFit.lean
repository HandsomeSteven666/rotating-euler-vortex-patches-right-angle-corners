import VortexM2.CassisTests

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

open Calyx (scan bit value)
open Holly (arg width scale transform trans_ok)
open Petal (entries)
variable {l₀ c₀ r₀ a₀ b₀ : ℤ} {P₀ : Poly}


def Vector.eval (v : Vector) (x : ℝ) : ℂ := ⟨Petal.poly v.r x,Petal.poly v.i x⟩
def Vector.val (v : Vector) (t : ℝ) := v.eval (loc t)

structure Fit (m : ℕ) (F : ℝ → ℝ) (t : ℝ) : Prop where
  angle : |Holly.angle m t-atTime (data m).e t| ≤ 1/2^84
  slope : |atTime (data m).s t-Maple.slope (Sepal.source m) (Grove.angle t)| ≤ 1/2^78
  motion : ‖Maple.vector m F (Grove.angle t)-(data m).v.val t‖ ≤ 1/2^76

theorem fit (hp : Profile m F M) (ht : t ∈ Icc (14:ℝ) 78) : Fit m F t := by
  obtain ⟨i,x,hs⟩ := cover ht
  have hi : i < 10 := Nat.lt_succ_of_le hs.range.2
  have hc := passed hp.order hs.range
  simp only [test,Bool.and_eq_true] at hc
  have he := fits_ok hs hc.1.1.1
  have hr := fits_ok hs hc.1.1.2
  have hj := fits_ok hs hc.1.2
  have hg := fits_ok hs hc.2
  rw [Int.cast_one,one_mul] at hr hj hg
  have hv : ‖Petal.vector m i t-(data m).v.val t‖ ≤ 1/2^83 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im,abs_sub_comm,abs_sub_comm (Petal.vector m i t).im]
    exact (add_le_add hr hj).trans (by norm_num)
  constructor
  · have hm : 2 ≤ (m:ℝ) := by exact_mod_cast hp.order.1
    have hn : 0 < (m:ℝ) := by linarith only [hm]
    rw [Int.cast_natCast] at he
    have hl : |m*atTime (data m).e t-Grove.angle t| ≤ 1/2^84+1/2^101 :=
      (abs_sub_le _ _ _).trans (add_le_add he (Stem.frequency_bound hi hs.mem))
    rw [Holly.angle,abs_sub_comm,sub_div' hn.ne',mul_comm (atTime _ _),abs_div,abs_of_pos hn,
      div_le_iff₀ hn]
    linarith only [hl,hm]
  · exact (abs_sub_le _ _ _).trans
      ((add_le_add hg (Birch.uniform hp.order hi hs.mem)).trans (by norm_num))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (Maple.accurate hp.near hi hs.mem) hv).trans (by norm_num))

end
end VortexM2.Cassis
