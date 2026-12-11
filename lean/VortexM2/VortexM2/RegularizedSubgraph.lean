import VortexM2.InitialProfileSmooth

open Set MeasureTheory
namespace VortexM2

noncomputable def regPolarSource (ε : ℝ) (z : ℂ) (p : ℝ×ℝ) : ℝ :=
  Real.exp (-p.2)*regularizedLog ε (z-expPolar (p.2/2) (p.1/2))

theorem regPolarSource_contDiff {ε : ℝ} (he : 0<ε) (z : ℂ) :
    ContDiff ℝ 1 (regPolarSource ε z) := by
  have hco : ContDiff ℝ 1 (fun r : ℝ => (r:ℂ)) := Complex.ofRealCLM.contDiff
  have hθ : ContDiff ℝ 1 (fun p : ℝ×ℝ => p.1/2) := contDiff_fst.div_const 2
  have hy : ContDiff ℝ 1 (fun p : ℝ×ℝ => -(p.2/2)) := (contDiff_snd.div_const 2).neg
  have hp : ContDiff ℝ 1 (fun p : ℝ×ℝ => expPolar (p.2/2) (p.1/2)) := by
    have hh := (hco.comp (Real.contDiff_exp.comp hy)).mul
      ((hco.comp (Real.contDiff_cos.comp hθ)).add
        ((hco.comp (Real.contDiff_sin.comp hθ)).mul (contDiff_const (c := Complex.I))))
    convert hh using 1
    funext p
    unfold expPolar
    change ((Real.exp (-(p.2/2)) : ℂ) * polarUnit (p.1/2)) =
      ((Real.exp (-(p.2/2)) : ℂ) *
        ((Real.cos (p.1/2) : ℂ) + (Real.sin (p.1/2) : ℂ) * Complex.I))
    congr 1
    apply Complex.ext <;> simp only [polarUnit,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,mul_one,sub_zero,add_zero,zero_add]
  let w := fun p : ℝ×ℝ => z-expPolar (p.2/2) (p.1/2)
  have hw : ContDiff ℝ 1 w := contDiff_const.sub hp
  have hr := Complex.reCLM.contDiff.comp hw
  have hi := Complex.imCLM.contDiff.comp hw
  have hq : ContDiff ℝ 1 (fun p => ‖w p‖^2+ε^2) := by
    convert ((hr.pow 2).add (hi.pow 2)).add (contDiff_const (c := ε^2)) using 1
    funext p
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  have hl := hq.log (fun p => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos he)).ne')
  unfold regPolarSource regularizedLog
  exact (Real.contDiff_exp.comp contDiff_snd.neg).mul (contDiff_const.mul hl)

theorem regPolarSource_angular {ε : ℝ} (he : 0<ε) (z : ℂ) (s y : ℝ) :
    fderiv ℝ (regPolarSource ε z) (s,y) (1,0) =
      -(Real.exp (-y)*regularizedLogDerivative ε (z-expPolar (y/2) (s/2))
        ((1/2:ℂ)*Complex.I*z)) := by
  have h := ((regPolarSource_contDiff he z).differentiable (by norm_num) (s,y)).hasFDerivAt
  have hline := HasFDerivAt.comp_hasDerivAt s h
    ((hasDerivAt_id s).prodMk (hasDerivAt_const (x:=s) y))
  have hp := (regularizedLog_sourceAngular_hasDerivAt he z y s).const_mul (Real.exp (-y))
  rw [← hline.deriv]
  change deriv (fun x => regPolarSource ε z (x,y)) s = _
  simp only [regPolarSource]
  rw [hp.deriv, mul_neg]

theorem initial_regularized_subgraph_deriv {ε : ℝ} (he : 0<ε) (z : ℂ)
    {s : ℝ} (hs : s∈Ioo (0:ℝ) Real.pi) :
    HasDerivAt (fun x => ∫ y in (0:ℝ)..initialNewtonProfile x, regPolarSource ε z (x,y))
      ((∫ y in (0:ℝ)..initialNewtonProfile s,
          -(Real.exp (-y)*regularizedLogDerivative ε (z-expPolar (y/2) (s/2))
            ((1/2:ℂ)*Complex.I*z))) +
        deriv initialNewtonProfile s*regPolarSource ε z (s,initialNewtonProfile s)) s := by
  simpa only [regPolarSource_angular he] using
    initial_subgraph_upperLimit_hasDeriv (regPolarSource_contDiff he z) hs

#print axioms initial_regularized_subgraph_deriv
end VortexM2
