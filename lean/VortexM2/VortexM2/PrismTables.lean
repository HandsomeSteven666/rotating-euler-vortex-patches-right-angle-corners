import VortexM2.PrismAccumulate
import VortexM2.PrismCell

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Exchange (Table)
variable {i j : ℕ}

def range (m : ℕ) (F : ℝ → ℝ) (i : ℕ) (t u v : ℝ) : Prop :=
  ∀ s ∈ piece i, kernel m F s t ∈ Icc u v

def absolute (m : ℕ) (F : ℝ → ℝ) (i : ℕ) (t u v : ℝ) : Prop :=
  ∀ s ∈ piece i, |kernel m F s t| ∈ Icc u v

theorem Order.tables (h : Order m F) (hi : i ∈ Ico 2 128) :
    (∃ a b, Table (range m F i) 0 Real.pi a b ∧ b-a ≤ Real.pi*meanWidth m/100) ∧
    (∃ a b, Table (absolute m F i) 0 Real.pi a b ∧ b ≤ Real.pi*meanNorm m/100) := by
  have hh := (ready h.small hi).2
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at hh
  constructor
  · have hv := evaluate (bill:=total m i) (terms:=span m i) (z:=1)
      (Q:=range m F i) rfl (fun _ => rfl)
      (fun j hj => ⟨_,_,fun _ ht _ hs => h.square hi hj hs ht,
        by rw [one_mul];exact span_limit m i j⟩) hh.1
    simpa only [one_mul] using hv
  have hv := evaluate (bill:=charge m i) (terms:=norm m i) (z:=0)
    (Q:=absolute m F i) rfl (fun _ => rfl)
    (fun j hj => ⟨0,(norm m i j:ℝ)/unit,
      fun _ ht _ hs => ⟨abs_nonneg _,norm_limit (h.square hi hj hs ht)⟩,by simp⟩) hh.2
  simpa only [zero_mul,sub_zero] using hv

theorem Order.integral (h : Order m F) (hs : s ∈ Ioc 0 Real.pi) :
    Integrable (kernel m F s) phaseMeasure ∧
    (∫ t, |kernel m F s t| ∂phaseMeasure) ≤ Real.pi*meanNorm m/100 := by
  obtain ⟨i,hi,he⟩ := locate hs
  obtain ⟨⟨_,_,ht,_⟩,_,_,ha,hv⟩ := h.tables hi
  have hf := h.meas s
  exact ⟨(ht.integral hf.aestronglyMeasurable
      (Eventually.of_forall fun _ _ _ hx => hx s he)).1,
    (ha.integral (continuous_abs.measurable.comp hf).aestronglyMeasurable
      (Eventually.of_forall fun _ _ _ hx => hx s he)).2.2.trans hv⟩

theorem absolute_two (hs : s ∈ Ioc 0 Real.pi) :
    (∫ t, |Exchange.logPair Scalar.old (Exchange.cut 2) s t| ∂phaseMeasure) ≤ 13 := by
  refine (two.integral hs).2.trans ?_
  norm_num [meanNorm]
  linarith only [Real.pi_lt_d2]

theorem absolute_three (hs : s ∈ Ioc 0 Real.pi) :
    (∫ t, |Exchange.logPair Solo.F (Exchange.cut 3) s t| ∂phaseMeasure) ≤ 10 := by
  refine (three.integral hs).2.trans ?_
  norm_num [meanNorm]
  linarith only [Real.pi_lt_d2]

end
end VortexM2.Prism
