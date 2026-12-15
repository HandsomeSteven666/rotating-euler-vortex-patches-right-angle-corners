import VortexM2.ClipTest
import VortexM2.MarginThreeOp
import VortexM2.MarginTwo

open Set MeasureTheory Filter
namespace VortexM2.Clip
noncomputable section
variable {d s y t x z a b r u v : ℝ} {F C : ℝ → ℝ} {m i j : ℕ}

open Rank Scalar FiniteCert

theorem mixed_int {l : ℕ} {T : Op} (p : Factors l) (P : Fin l → ℝ → ℝ)
    (h : Margin.Regular m F) (hf : Measurable F) (hi : Valid (physical m F))
    (hv : ∀ i t, p.v i t = P i t * (t * total m F t))
    (hb : ∀ i s, s ∈ Icc 0 Real.pi → Integrable (Margin.base m F (P i) s) phaseMeasure)
    (he : ∀ f x, (T f).1 x = pair (physical m F x) f) (i : Fin l) :
    Integrable (Margin.mixed m F (P i)) phaseMeasure := by
  have hj := Rank.joint_physical m hf
  have hm := dual_mass hi he
  exact (p.coeff_int hj hi hm i).congr
    (Margin.common p P h i (hv i) (hb i) (Rank.prod_int hj hi hm (p.iv i)))

theorem blend_int (h : Margin.Floor2) (d : ℝ) : Integrable (Dozen.blend d) phaseMeasure := by
  have ht (i : Dozen.Id) : Integrable (Dozen.q i) phaseMeasure :=
    mixed_int Dozen.correction Dozen.ratio (Margin.regular2 h)
      (clampedCandidate_continuous oldCoefficients).measurable old_valid
      (fun _ _ => rfl) (fun i _ hs => Dozen.scale_int i hs) (Margin.eval_two h) i
  exact integrable_finset_sum _ fun i _ => (ht i).const_mul _

def single (d s : ℝ) := Solo.u d * Solo.q s

theorem single_int (e : Margin.Est) (d : ℝ) : Integrable (single d) phaseMeasure := by
  have hm := Solo.profile_F.cont.measurable
  have hr := physical_int (m := 3) (by decide) hm Solo.cap_F
  have he : ∀ f x, (Margin.T3' e f).1 x = pair (Solo.R x) f := fun f x => physical_row 3 Solo.F x f
  have ht : Integrable Solo.q phaseMeasure :=
    mixed_int Solo.correction (fun _ => Solo.ratio) (Margin.regular3 e) hm hr
      (fun _ _ => rfl) (fun _ _ hs => Solo.scale_int hs) he 0
  exact ht.const_mul _

end
end VortexM2.Clip
