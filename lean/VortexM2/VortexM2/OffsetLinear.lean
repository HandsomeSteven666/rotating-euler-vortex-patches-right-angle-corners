import VortexM2.OffsetRemainder
import VortexM2.OffsetMass

open Set MeasureTheory Filter
namespace VortexM2.Offset
noncomputable section
open Sector Exchange
variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ} {F P C : ℝ → ℝ}

open Margin (w)

def radial (m : ℕ) (F : ℝ → ℝ) (t : ℝ) :=
  w m F t * Real.log (max (kernelN t (F t)) (Clip.limit (corner m)))

def vertical (m : ℕ) (F : ℝ → ℝ) (t : ℝ) := height m (F t)

def moment (P C : ℝ → ℝ) := mass (fun t => P t*C t)

/-- Only the last two moments depend on the correction column.
The argument A is its analytically integrated mass. -/
def linear (m : ℕ) (F P : ℝ → ℝ) (s A W J B H : ℝ) :=
  (2*w m F s*s*(baseLog m F s-Real.log (kernelN s (F s))))*A +
  (2*(s*P s)*(F s-baseLog m F s))*W + (2*(s*P s))*J +
  (-2*w m F s*s)*B + (2*w m F s*(s*kernelU s (F s)))*H

def fixed (m : ℕ) (F P : ℝ → ℝ) (s A : ℝ) :=
  linear m F P s A (mass (w m F)) (mass (radial m F))
    (moment P F) (moment P (vertical m F))

theorem split_kernel (m : ℕ) (F P : ℝ → ℝ) (s t : ℝ) :
    Exchange.kernel m F P (cut m) (corner m) s t =
    linear m F P s (P t) (w m F t) (radial m F t) (P t*F t) (P t*vertical m F t) +
      remainder m F P s t := by
  unfold Exchange.kernel linear radial vertical remainder changeWeight
  ring

theorem combine {W J B H R : ℝ → ℝ} (m : ℕ) (F : ℝ → ℝ) (s : ℝ)
    (hp : Integrable P phaseMeasure) (hw : Integrable W phaseMeasure)
    (hj : Integrable J phaseMeasure) (hb : Integrable B phaseMeasure)
    (hh : Integrable H phaseMeasure) (hr : Integrable R phaseMeasure) :
    (∫ t, linear m F P s (P t) (W t) (J t) (B t) (H t) + R t ∂phaseMeasure) =
      linear m F P s (mass P) (mass W) (mass J) (mass B) (mass H) + mass R := by
  unfold linear mass
  rw [integral_add (((((hp.const_mul _).add'' (hw.const_mul _)).add''
    (hj.const_mul _)).add'' (hb.const_mul _)).add'' (hh.const_mul _)) hr,
    integral_add ((((hp.const_mul _).add'' (hw.const_mul _)).add'' (hj.const_mul _)).add''
      (hb.const_mul _)) (hh.const_mul _),
    integral_add (((hp.const_mul _).add'' (hw.const_mul _)).add'' (hj.const_mul _)) (hb.const_mul _),
    integral_add ((hp.const_mul _).add'' (hw.const_mul _)) (hj.const_mul _),
    integral_add (hp.const_mul _) (hw.const_mul _)]
  simp only [integral_const_mul]

theorem radial_cont (m : ℕ) (hf : Continuous F) : Continuous (radial m F) := by
  have hw : Continuous (w m F) := (weight_cont m).comp hf
  exact hw.mul (log_max_cont (F:=fun t => kernelN t (F t)) (by unfold kernelN;fun_prop)
    (corner_mem m).1)

theorem vertical_cont (m : ℕ) (hf : Continuous F) : Continuous (vertical m F) := by
  unfold vertical height weight
  fun_prop

theorem remainder_cont (m : ℕ) (hf : Continuous F) (hp : ContinuousOn P (Icc 0 Real.pi))
    (s : ℝ) : ContinuousOn (remainder m F P s) (Icc 0 Real.pi) := by
  have hb := log_max_cont (F:=fun t => kernelDminus s (F s) t (F t))
    (by unfold kernelDminus;fun_prop) (cut_mem m).1
  have hc := log_max_cont (F:=fun t => kernelDplus s (F s) t (F t))
    (by unfold kernelDplus;fun_prop) (cut_mem m).1
  have hd : Continuous (logPair F (cut m) s) := hb.add hc
  have hw : Continuous (w m F) := (weight_cont m).comp hf
  exact (continuousOn_const.mul ((continuousOn_const.mul hw.continuousOn).sub
    (hp.mul continuousOn_const))).mul (continuousOn_const.sub hd.continuousOn)

theorem profile_eq (m : ℕ) (hf : Continuous F) (hp : ContinuousOn P (Icc 0 Real.pi)) (s : ℝ) :
    profile m F P s = fixed m F P s (mass P) + mass (remainder m F P s) := by
  have hi {G : ℝ → ℝ} (hg : ContinuousOn G (Icc 0 Real.pi)) : Integrable G phaseMeasure :=
    hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hw : Continuous (w m F) := (weight_cont m).comp hf
  have he : Exchange.kernel m F P (cut m) (corner m) s =
      fun t => linear m F P s (P t) (w m F t) (radial m F t) (P t*F t)
        (P t*vertical m F t) + remainder m F P s t :=
    funext (split_kernel m F P s)
  rw [profile,he]
  exact combine m F s (hi hp) (hi hw.continuousOn) (hi (radial_cont m hf).continuousOn)
    (hi (hp.mul hf.continuousOn)) (hi (hp.mul (vertical_cont m hf).continuousOn))
    (hi (remainder_cont m hf hp s))

end
end VortexM2.Offset
