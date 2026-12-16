import VortexM2.ScaleExpControls

open Set
namespace VortexM2.ScaleExp
noncomputable section
open Fine (scale scale_pos)
variable {s r t x y : ℝ} {z u v : ℂ} {m k n j d : ℕ}

open Orbit (noise)
open GlobalQ (gr)
variable {A : Wall.Poly}

def input (A : Wall.Poly) (m n : ℕ) := (gr A n).toNat / m

theorem cast_cost {a : ℤ} (hx : 0 ≤ x) (he : |x-(a:ℝ)/scale| ≤ y) :
    |x-(a.toNat:ℝ)/scale| ≤ y := by
  rcases le_total 0 a with h|h
  · rwa [← Int.cast_natCast,Int.toNat_of_nonneg h]
  · have hz : (a:ℝ) ≤ 0 := by exact_mod_cast h
    rw [show a.toNat = 0 by omega,Nat.cast_zero,zero_div,sub_zero,abs_of_nonneg hx]
    exact le_trans ((le_sub_self_iff x).mpr (div_nonpos_of_nonpos_of_nonneg hz scale_pos.le))
      ((le_abs_self _).trans he)

theorem tiny (hs : s ∈ Icc Tail.cut Real.pi) :
    1/(scale:ℝ) ≤ noise s/16 :=
  (by norm_num [scale] : (1:ℝ)/scale ≤ 1/2^206/16).trans
    (div_le_div_of_nonneg_right (Orbit.tiny hs) (by norm_num))

theorem step (hs : s ∈ Icc Tail.cut Real.pi) (hm : 1 ≤ m) (hx : 0 ≤ x)
    (he : |x-GlobalQ.height A n| ≤ noise s/16) :
    |x/m - (input A m n:ℝ)/scale| ≤ noise s/2 := by
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hb := cast_cost (a:=gr A n) hx he
  have ht : |x/m - ((gr A n).toNat:ℝ)/m/scale| ≤ noise s/16 := by
    rw [div_right_comm ((gr A n).toNat:ℝ),← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le hp)]
    exact (div_le_self (abs_nonneg _) hp).trans hb
  have hh := div_le_div_of_nonneg_right (LogFit.div_error (gr A n).toNat hm) scale_pos.le
  rw [← abs_of_pos scale_pos,← abs_div,sub_div,abs_of_pos scale_pos] at hh
  exact (abs_sub_le _ _ _).trans ((add_le_add ht (hh.trans (tiny hs))).trans
    (by linarith only [Orbit.nn s]))

theorem rad_cost (hs : s ∈ Icc Tail.cut Real.pi) (hm : 1 ≤ m) (hx : x ∈ Icc 0 20)
    (he : |x-GlobalQ.height A n| ≤ noise s/16) :
    read (radius (input A m n)) ∈ Icc (0:ℝ) 1 ∧
      |Primitive.rad m x-read (radius (input A m n))| ≤ noise s := by
  have ht := step hs hm hx.1 he
  have hp := div_le_self hx.1 (show (1:ℝ) ≤ m by exact_mod_cast hm)
  have hl := Orbit.small (Orbit.range hs)
  have hu : (input A m n:ℝ)/scale ≤ 32 := by
    linarith only [hp,hx.2,hl,(abs_le.mp ht).1,show 16*Orbit.eps ≤ 1 by norm_num [Orbit.eps]]
  have hh : noise s/2+1/2^258 ≤ noise s := by
    linarith only [Orbit.tiny hs,show (2:ℝ)/2^258 ≤ 1/2^206 by norm_num]
  have hd := exp_lip (div_nonneg hx.1 (Nat.cast_nonneg m))
    (show 0 ≤ (input A m n:ℝ)/scale by positivity)
  have ha : read 0 = 0 := by simp [read]
  have hr : Primitive.rad m x ∈ Icc (read 0) 1 := by
    rw [ha]
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (div_nonneg hx.1 (Nat.cast_nonneg _)))⟩
  have hv := clip_cost (i:=(run (negative (input A m n))).re) hr
    ((abs_sub_le _ _ _).trans ((add_le_add (hd.trans ht) (exponential hu)).trans hh))
  rw [ha] at hv
  exact hv

end
end VortexM2.ScaleExp
