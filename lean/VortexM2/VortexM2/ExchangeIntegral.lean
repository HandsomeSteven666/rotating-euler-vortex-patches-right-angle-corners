import VortexM2.ExchangeTableSound

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

def Enclosed (m : ℕ) (F P : ℝ → ℝ) (s u v : ℝ) : Prop :=
  ∃ r ∈ Ioc (0:ℝ) Real.pi, ∃ p ∈ Ioc (0:ℝ) Real.pi, ∃ b l k,
    Oscillation m F P s r b ∧
    Table (fun t a c => kernel m F P r p s t ∈ Icc a c) 0 Real.pi l k ∧
    u ≤ l-(4*r*b+4*p*|s*P s|) ∧ k+(4*r*b+4*p*|s*P s|) ≤ v

theorem kernel_meas (m : ℕ) (hf : Measurable F) (hp : Measurable P) (s r p : ℝ) :
    Measurable (kernel m F P r p s) := by
  unfold kernel logPair changeWeight Margin.w height weight kernelDminus kernelDplus kernelN
  fun_prop

theorem term_meas (m : ℕ) (hf : Measurable F) (hp : Measurable P) (s : ℝ) :
    Measurable (Margin.integralTerm m F P s) := by
  unfold Margin.integralTerm Margin.W Margin.w Margin.value kernelW height weight
    kernelDminus kernelDplus kernelN
  fun_prop

theorem integral_gap {g f e : ℝ → ℝ} (hf : Measurable f) (hg : Integrable g phaseMeasure)
    (he : Integrable e phaseMeasure) (h : ∀ᵐ t ∂phaseMeasure, |f t-g t| ≤ e t) :
    (∫ t, f t ∂phaseMeasure) ∈ Icc
      ((∫ t, g t ∂phaseMeasure)-(∫ t, e t ∂phaseMeasure))
      ((∫ t, g t ∂phaseMeasure)+(∫ t, e t ∂phaseMeasure)) := by
  rw [← integral_sub hg he,← integral_add hg he]
  apply (trap hf.aestronglyMeasurable (hg.sub he) (hg.add he) _).2
  filter_upwards [h] with t ht
  simp only [Pi.sub_apply,Pi.add_apply,mem_Icc]
  rw [abs_le] at ht
  constructor <;> linarith only [ht.1,ht.2]

theorem Enclosed.bound (hh : Enclosed m F P s u v) (hf : Ridge.Data F)
    (hm : Measurable P) (hs : s ∈ Ioc 0 Real.pi) : Margin.mixed m F P s ∈ Icc u v := by
  obtain ⟨r,hr,p,hp,b,l,k,hb,ht,hl,hu⟩ := hh
  obtain ⟨hi,he⟩ := ht.integral (kernel_meas m hf.meas hm s r p).aestronglyMeasurable
    (Eventually.of_forall fun _ _ _ hx => hx)
  have hg := integral_gap (term_meas m hf.meas hm s) hi
    (((cover_int s r).const_mul b).add'' ((Clip.extra_int m hf hp.1).const_mul |s*P s|))
    ((regular_ae s).mono fun _ hh => local_error hf hs hr.1 hp.1 hb hh)
  rw [integral_add ((cover_int s r).const_mul b) ((Clip.extra_int m hf hp.1).const_mul |s*P s|),
    integral_const_mul,integral_const_mul,cover_mass hs hr] at hg
  have ha := mul_le_mul_of_nonneg_left (Clip.fee0_bounds m hf hp).2 (abs_nonneg (s*P s))
  rw [Clip.fee0] at ha
  unfold Margin.mixed
  constructor <;> linarith only [he.1,he.2,hg.1,hg.2,hl,hu,ha]

end
end VortexM2.Exchange
