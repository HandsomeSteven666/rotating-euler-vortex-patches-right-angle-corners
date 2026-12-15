import VortexM2.LayerIntegral

open Set MeasureTheory Filter
namespace VortexM2.Layer
open Sector Band Vertical Source
noncomputable section
variable {m : ℕ} {d t y r s x z a b u v p q g c : ℝ} {G : ℝ → ℝ}

theorem tail_sub {f : ℝ → ℝ} (hf : Continuous f) (h : a ≤ c) :
    (∫ s in c..Real.pi, f s) -
      ((∫ s in a..Real.pi, max (-f s) 0) - ∫ s in c..Real.pi, max (-f s) 0) ≤
      min (∫ s in a..Real.pi, f s) (∫ s in c..Real.pi, f s) := by
  let g (s : ℝ) := max (-f s) 0
  have hg : Continuous g := hf.neg.max continuous_const
  have ia := hf.intervalIntegrable (μ := volume) a c
  have ib := hg.intervalIntegrable (μ := volume) a c
  have hh : 0 ≤ ∫ s in a..c, g s := intervalIntegral.integral_nonneg h
    (fun s _ => le_max_right _ _)
  have hl : 0 ≤ ∫ s in a..c, f s+g s := intervalIntegral.integral_nonneg h (by
    intro s _
    unfold g
    linarith only [le_max_left (-f s) (0:ℝ)])
  rw [intervalIntegral.integral_add ia ib] at hl
  have ha := intervalIntegral.integral_add_adjacent_intervals ia (hf.intervalIntegrable c Real.pi)
  have hb := intervalIntegral.integral_add_adjacent_intervals ib (hg.intervalIntegrable c Real.pi)
  unfold g at hl hh hb
  apply le_min <;> linarith only [hh,hl,ha,hb]

theorem improves (m : ℕ) (hd : d ∈ Ioc 0 Real.pi) :
    Cell.score m false d ≤ score m d := by
  have hw := Cell.walls m
  let f := smallTest m d
  have hf : Integrable f (rect (8/5)) := test_int _ _ _ _ ⟨hd.1.le,hd.2⟩
  obtain ⟨i,hi⟩ := horizontal hw.Lmono hf
  obtain ⟨j,hj⟩ := horizontal hw.Umono (neg_int hf)
  obtain ⟨k,hk⟩ := horizontal hw.Lmono (neg_int hf)
  have l : Integrable (fun y => horiz (Cell.top m) (Source.negPart f) y -
      horiz (Cell.bot m) (Source.negPart f) y) (heightMeasure (8/5)) := j.sub k
  have he : (∫ y, horiz (Cell.bot m) f y - (horiz (Cell.top m) (Source.negPart f) y -
      horiz (Cell.bot m) (Source.negPart f) y) ∂heightMeasure (8/5)) ≤
      ∫ y, minimum m d y ∂heightMeasure (8/5) := by
    refine integral_mono_ae (i.sub l) (integrable m hd) ?_
    have hn : ∀ᵐ y ∂heightMeasure (8/5), y ≠ Cell.bot m d :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 (8/5)) measurableSet_Ioc] with y hy hy'
    have hc : Continuous (fun s => f (s,y)) := by
      unfold f smallTest Source.test W V
      dsimp only
      exact (continuous_const.mul (kernelW_angle_continuous d _ y hy'.1 hy.symm)).sub
        (continuous_const.mul (continuous_const.mul (kernelU_angle_continuous hy'.1)))
    exact tail_sub hc (cut_anti hw.order y)
  rw [integral_sub i l,integral_sub j k,← hi,← hj,← hk] at he
  have hp := hd.1
  simp only [Cell.score,Bool.false_eq_true,if_false,Source.ribbon,score]
  exact div_le_div_of_nonneg_right he (by positivity : 0 ≤ 4*Real.pi*d^2)

end
end VortexM2.Layer
