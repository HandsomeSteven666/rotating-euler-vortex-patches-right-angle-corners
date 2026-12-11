import VortexM2.PatchStreamC1
import VortexM2.RootRadialNonzero

namespace VortexM2
open Set Filter
open scoped Topology

noncomputable def polarStreamResidual (G : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  4*(correctedPatchStream G (expPolar (p.2/2) (p.1/2))-correctedPatchStream G 1)

theorem polarStreamResidual_contDiff_one {G : ℝ → ℝ} (hG : Continuous G)
    (hB : Bornology.IsBounded (patch G)) : ContDiff ℝ 1 (polarStreamResidual G) := by
  have hP : ContDiff ℝ 1 (fun p : ℝ × ℝ => expPolar (p.2/2) (p.1/2)) := by
    have hco : ContDiff ℝ 1 (fun r : ℝ => (r : ℂ)) := Complex.ofRealCLM.contDiff
    have hd : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1/2) := contDiff_fst.div_const 2
    have ht : ContDiff ℝ 1 (fun p : ℝ × ℝ => -(p.2/2)) := (contDiff_snd.div_const 2).neg
    have hh := (hco.comp (Real.contDiff_exp.comp ht)).mul
      ((hco.comp (Real.contDiff_cos.comp hd)).add ((hco.comp (Real.contDiff_sin.comp hd)).mul (contDiff_const (c := Complex.I))))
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
  unfold polarStreamResidual
  exact contDiff_const.mul (((correctedPatchStream_contDiff_one hG hB).comp hP).sub contDiff_const)

theorem polarStreamResidual_eq {G : ℝ → ℝ} (hG : Continuous G)
    (h0 : ∀ s∈Icc (0:ℝ) Real.pi, 0 ≤ G s) {Y : ℝ} (hY : 0 ≤ Y)
    (hcap : ∀ s∈Ioc (0:ℝ) Real.pi, G s ≤ Y) {d t : ℝ} (hd : d∈Icc 0 Real.pi) (ht : 0 ≤ t) :
    polarStreamResidual G (d,t) = unnormalizedResidual G d t := by
  have hh := patch_corrected_trace_eq_residual hG h0 hd.1 hd.2 ht hY hcap
  unfold polarStreamResidual correctedPatchStream
  simp only [norm_one,one_pow,mul_one]
  linarith

#print axioms polarStreamResidual_contDiff_one
#print axioms polarStreamResidual_eq
end VortexM2
