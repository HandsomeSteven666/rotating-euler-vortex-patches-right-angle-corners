import VortexM2.BoughJump

open Set MeasureTheory Filter
namespace VortexM2.Bough
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Complex (exp log)
variable {f g v w : ℂ → ℂ}

theorem log_holo (hw : Root W) (hu : Tiny (v Z)) (ha : Apart (f Z) (g Z))
    (hv : AnalyticAt ℂ v Z) (hf : AnalyticAt ℂ f Z) (hg : AnalyticAt ℂ g Z) :
    AnalyticAt ℂ (fun t => log (gap (v t) W (f t) (g t))) Z := by
  have hh : AnalyticAt ℂ (fun t => gap (v t) W (f t) (g t)) Z := by
    by_cases he : W = 1
    · simp only [gap,if_pos he,chord]
      exact ((hv.mul hf).cexp.sub (hv.mul hg).cexp).div hv hu.1
    · simp only [gap,if_neg he]
      exact (hv.mul hf).cexp.sub (analyticAt_const.mul (hv.mul hg).cexp)
  exact (analyticAt_clog (gap_slit hw hu ha)).comp
    (f:=fun t => gap (v t) W (f t) (g t)) hh

theorem chunk_holo (hw : Root W) (hu : Tiny (v Z)) (ha : Apart (f Z) (g Z))
    (hb : Apart (f Z) (w Z)) (hv : AnalyticAt ℂ v Z) (hf : AnalyticAt ℂ f Z)
    (hg : AnalyticAt ℂ g Z) (ht : AnalyticAt ℂ w Z) :
    AnalyticAt ℂ (fun t => chunk (v t) W (f t) (g t) (w t)) Z := by
  have he := (log_holo hw hu ha hv hf hg).sub (log_holo hw hu hb hv hf ht)
  have hl := (hv.mul hf).cexp
  have hc : AnalyticAt ℂ (fun _ : ℂ => W) Z := analyticAt_const
  have hy := hc.mul (hv.mul hg).cexp
  have hq := hc.mul (hv.mul ht).cexp
  exact ((((hl.pow 2).sub (hy.pow 2)).mul he).sub ((hq.sub hy).mul (hl.add hq))).div hv hu.1

theorem chunk_bound (hw : Root W) (hu : Tiny U) (ha : Apart X Y) (hb : Apart X B) :
    ‖chunk U W X Y B‖ ≤ 2^19 := by
  have hh {V : ℂ} (hv : ‖V‖ ≤ 128) : ‖exp (U*X)+W*exp (U*V)‖ ≤ 4 :=
    (norm_add_le _ _).trans ((add_le_add (exp_le hu ha.left) (term_le hw hu hv)).trans
      (by norm_num))
  rw [chunk,norm_div,div_le_iff₀ (norm_pos_iff.mpr hu.1)]
  refine (norm_sub_le _ _).trans ?_
  rw [sq_sub_sq,mul_assoc,norm_mul,norm_mul,norm_mul]
  have he := mul_le_mul (hh ha.right) (jump_le hw hu ha hb) (by positivity) (by norm_num)
  have ht := mul_le_mul (term_diff hw hu ha.right hb.right) (hh hb.right)
    (norm_nonneg _) (by positivity)
  linarith only [he,ht,norm_nonneg U]

end
end VortexM2.Bough
