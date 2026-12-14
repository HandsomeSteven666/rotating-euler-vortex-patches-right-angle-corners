import VortexM2.TipBudget

open Set MeasureTheory Filter
namespace VortexM2.Tip
open Sector Band
noncomputable section
variable {m : ℕ} {d s y t z : ℝ}

theorem total (hd : d ∈ Cell.Tiny) : Integrable (profile d) phaseMeasure ∧
    32/25*d ≤ 1/(4*Real.pi) * ∫ s, profile d s ∂phaseMeasure := by
  have hp := hd.1
  have h1 := price1 hd
  have h2 := price2 hd
  obtain ⟨ia,ea⟩ := onPhase le_rfl hp.le (Cell.tiny_phase hd).2 (core_int d).1
  obtain ⟨ib,eb⟩ := onPhase hp.le (by linarith [tiny hd]) (by linarith [Real.pi_gt_three]) h1.1
  obtain ⟨ic,ec⟩ := onPhase (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three]) h2.1
  have ik : Integrable (fun _ : ℝ => 37/50*d) phaseMeasure :=
    (continuous_const.intervalIntegrable 0 Real.pi).1
  have ek : (∫ _ : ℝ, 37/50*d ∂phaseMeasure) = Real.pi*(37/50*d) := by
    rw [phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  refine ⟨((ik.add'' ia).add'' ib).add'' ic,?_⟩
  unfold profile
  rw [integral_add ((ik.add'' ia).add'' ib) ic,integral_add (ik.add'' ia) ib,integral_add ik ia,
    ek,ea,eb,ec,(core_int d).2,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  linarith only [h1.2,h2.2,mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hp.le,hp]

theorem slope (hm : 5 ≤ m) (hd : d ∈ Cell.Tiny) (ht : t ∈ Cell.Range d) :
    Cell.Minorant m d t :=
  ⟨profile d,(total hd).1,fun _ h _ hy => point hm hd ht h hy,(total hd).2⟩

theorem boundary_bound {G : ℝ → ℝ} (hm : 5 ≤ m) (hg : G ∈ Cell.band m)
    (hd : d ∈ Cell.Tiny) (ht : t ∈ Cell.Range d) :
    32/25*d ≤ boundary m G d t :=
  Cell.minorant_bound hd hg (slope hm hd ht)

#print axioms slope
#print axioms boundary_bound

end
end VortexM2.Tip
