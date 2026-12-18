import VortexM2.BoughApart
import VortexM2.LensRoots

open Set MeasureTheory Filter
namespace VortexM2.Bough
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Complex (exp log)
open scoped Classical

def gap (U W X Y : ℂ) :=
  if W = 1 then chord U X Y else exp (U*X)-W*exp (U*Y)

def jump (U W X Y B : ℂ) := log (gap U W X Y)-log (gap U W X B)

def chunk (U W X Y B : ℂ) :=
  ((exp (U*X)^2-(W*exp (U*Y))^2)*jump U W X Y B -
    (W*exp (U*B)-W*exp (U*Y))*(exp (U*X)+W*exp (U*B)))/U

structure Root (W : ℂ) : Prop where
  norm : ‖W‖ = 1
  cases : W = 1 ∨ W.re ≤ 0

theorem off_right (hw : Root W) (hne : W ≠ 1) (hu : Tiny U) (ha : Apart X Y) :
    1/2 ≤ (exp (U*X)-W*exp (U*Y)).re := by
  have hx := (Complex.abs_re_le_norm _).trans (exp_near hu ha.left)
  have hh : ‖W*exp (U*Y)-W‖ ≤ 1/100 := by
    rw [← mul_sub_one,norm_mul,hw.norm,one_mul]
    exact exp_near hu ha.right
  have hy := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.sub_re,Complex.one_re,abs_le] at hx
  rw [Complex.sub_re,abs_le] at hy
  rw [Complex.sub_re]
  linarith only [hx.1,hy.2,hw.cases.resolve_left hne]

theorem gap_slit (hw : Root W) (hu : Tiny U) (ha : Apart X Y) :
    gap U W X Y ∈ Complex.slitPlane := by
  unfold gap
  split
  · exact (ha.log hu).1
  next h => exact Or.inl (lt_of_lt_of_le (by norm_num) (off_right hw h hu ha))

theorem term_le (hw : Root W) (hu : Tiny U) (hy : ‖Y‖ ≤ 128) :
    ‖W*exp (U*Y)‖ ≤ 2 := by
  rw [norm_mul,hw.norm,one_mul]
  exact exp_le hu hy

theorem term_diff (hw : Root W) (hu : Tiny U) (hy : ‖Y‖ ≤ 128) (hb : ‖B‖ ≤ 128) :
    ‖W*exp (U*B)-W*exp (U*Y)‖ ≤ 512*‖U‖ := by
  rw [← mul_sub,norm_mul,hw.norm,one_mul]
  exact exp_diff hu hb hy

theorem jump_le (hw : Root W) (hu : Tiny U) (ha : Apart X Y) (hb : Apart X B) :
    ‖exp (U*X)-W*exp (U*Y)‖ * ‖jump U W X Y B‖ ≤ 65536*‖U‖ := by
  by_cases h : W = 1
  · subst W
    simp only [jump,gap,if_pos,one_mul]
    have hh := (norm_sub_le _ _).trans (add_le_add (ha.log hu).2 (hb.log hu).2)
    exact (mul_le_mul (exp_diff hu ha.left ha.right) hh (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hg := Lens.log_diff (off_right hw h hu ha) (off_right hw h hu hb)
  rw [sub_sub_sub_cancel_left] at hg
  have he := hg.trans (mul_le_mul_of_nonneg_left (term_diff hw hu ha.right hb.right)
    (by norm_num))
  have hh := (norm_sub_le _ _).trans (add_le_add (exp_le hu ha.left) (term_le hw hu ha.right))
  simp only [jump,gap,if_neg h]
  exact (mul_le_mul hh he (norm_nonneg _) (by norm_num)).trans
    (by linarith only [norm_nonneg U])

end
end VortexM2.Bough
