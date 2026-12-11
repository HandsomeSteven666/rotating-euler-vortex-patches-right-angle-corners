import VortexM2.RegularizedSubgraph

namespace VortexM2

noncomputable def signedRegPolarSource (ε : ℝ) (z : ℂ) (p : ℝ×ℝ) : ℝ :=
  regPolarSource ε z p + regPolarSource ε z (p.1+2*Real.pi,p.2) -
    regPolarSource ε z (-p.1,p.2) - regPolarSource ε z (2*Real.pi-p.1,p.2)

theorem signedRegPolarSource_contDiff {ε : ℝ} (he : 0<ε) (z : ℂ) :
    ContDiff ℝ 1 (signedRegPolarSource ε z) := by
  have hf := regPolarSource_contDiff he z
  exact ((hf.add (hf.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd))).sub
    (hf.comp (contDiff_fst.neg.prodMk contDiff_snd))).sub
    (hf.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))

theorem polarUnit_add_two_pi (q : ℝ) : polarUnit (q+2*Real.pi) = polarUnit q := by
  simp [polarUnit,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem expPolar_add_two_pi (y q : ℝ) : expPolar y (q+2*Real.pi) = expPolar y q := by
  simp [expPolar,polarUnit_add_two_pi]

@[simp] theorem signedRegPolarSource_at_zero (ε : ℝ) (z : ℂ) (y : ℝ) :
    signedRegPolarSource ε z (0,y) = 0 := by
  unfold signedRegPolarSource
  simp only [zero_add,neg_zero,sub_zero]
  ring

@[simp] theorem signedRegPolarSource_at_pi (ε : ℝ) (z : ℂ) (y : ℝ) :
    signedRegPolarSource ε z (Real.pi,y) = 0 := by
  have h₁ : 2*Real.pi-Real.pi = Real.pi := by ring
  have h₂ : regPolarSource ε z (Real.pi+2*Real.pi,y) = regPolarSource ε z (-Real.pi,y) := by
    unfold regPolarSource
    rw [show (Real.pi+2*Real.pi)/2 = (-Real.pi)/2+2*Real.pi by ring,
      expPolar_add_two_pi]
  unfold signedRegPolarSource
  simp only [h₁,h₂]
  ring

noncomputable def regAngularDensity (ε : ℝ) (z : ℂ) (s y : ℝ) : ℝ :=
  Real.exp (-y)*regularizedLogDerivative ε
    (z-expPolar (y/2) (s/2)) ((1/2:ℂ)*Complex.I*z)

theorem regPolarSource_hasAngularDeriv {ε : ℝ} (he : 0<ε) (z : ℂ) (s y : ℝ) :
    HasDerivAt (fun x => regPolarSource ε z (x,y)) (-(regAngularDensity ε z s y)) s := by
  have h := ((regPolarSource_contDiff he z).differentiable (by norm_num) (s,y)).hasFDerivAt
  have hline := HasFDerivAt.comp_hasDerivAt s h
    ((hasDerivAt_id s).prodMk (hasDerivAt_const (x:=s) y))
  change HasDerivAt (fun x => regPolarSource ε z (x,y)) _ s at hline
  simpa only [regAngularDensity,regPolarSource_angular he] using hline

theorem signedRegPolarSource_hasAngularDeriv {ε : ℝ} (he : 0<ε) (z : ℂ) (s y : ℝ) :
    HasDerivAt (fun x => signedRegPolarSource ε z (x,y))
      (-(regAngularDensity ε z s y + regAngularDensity ε z (s+2*Real.pi) y +
          regAngularDensity ε z (-s) y + regAngularDensity ε z (2*Real.pi-s) y)) s := by
  have h₁ := regPolarSource_hasAngularDeriv he z s y
  have h₂ := (regPolarSource_hasAngularDeriv he z (s+2*Real.pi) y).comp s
    ((hasDerivAt_id s).add_const (2*Real.pi))
  have h₃ := (regPolarSource_hasAngularDeriv he z (-s) y).comp s (hasDerivAt_id s).neg
  have h₄ := (regPolarSource_hasAngularDeriv he z (2*Real.pi-s) y).comp s
    ((hasDerivAt_const (x:=s) (2*Real.pi)).sub (hasDerivAt_id s))
  have hh := ((h₁.add h₂).sub h₃).sub h₄
  convert hh using 1
  simp only [id,one_mul,mul_one,zero_sub,mul_neg]
  ring

#print axioms signedRegPolarSource_contDiff
#print axioms signedRegPolarSource_at_pi
#print axioms signedRegPolarSource_hasAngularDeriv
end VortexM2
