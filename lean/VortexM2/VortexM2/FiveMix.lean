import VortexM2.FiveStep

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

variable {f : ℝ → ℝ}

theorem piece_height (hf : G s ∈ Icc 0 a) (f : ℝ → ℝ) :
    (∫ y, piece G f (s,y) ∂heightMeasure a) = G s * f s := by
  have hset : Iic (G s) ∩ Ioc 0 a = Ioc 0 (G s) := by
    ext y
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    exact ⟨fun ⟨h,l,_⟩ => ⟨l,h⟩,fun ⟨l,h⟩ => ⟨h,l,h.trans hf.2⟩⟩
  change (∫ y, (Iic (G s)).indicator (fun _ => f s) y ∂heightMeasure a) = _
  rw [integral_indicator measurableSet_Iic,heightMeasure,Measure.restrict_restrict measurableSet_Iic,
    hset,← intervalIntegral.integral_of_le hf.1,intervalIntegral.integral_const,smul_eq_mul,sub_zero]

theorem mixing (hd : d ≤ Real.pi) (ha : 0 ≤ a) (hg : Monotone G)
    (hc : ∀ s ∈ Ioc d Real.pi, G s ∈ Icc 0 a) (hf : Integrable f (arc d))
    (h : ∀ r ∈ Icc d Real.pi, (∫ s in r..Real.pi, f s) ≤ b) :
    Integrable (fun s => G s * f s) (arc d) ∧
      (∫ s, G s * f s ∂arc d) ≤ a*b := by
  have hi := piece_int hg hf a
  have he : (fun s => ∫ y, piece G f (s,y) ∂heightMeasure a) =ᵐ[arc d] fun s => G s * f s := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc d Real.pi) measurableSet_Ioc] with s hs using piece_height (hc s hs) f
  refine ⟨hi.integral_prod_left.congr he,?_⟩
  rw [← integral_congr_ae he,← integral_prod _ hi,integral_prod_symm _ hi]
  have hu : (∫ y, (∫ s, piece G f (s,y) ∂arc d) ∂heightMeasure a) ≤
      ∫ _, b ∂heightMeasure a := by
    apply integral_mono hi.integral_prod_right (integrable_const _)
    intro y
    obtain ⟨r,hr,hr'⟩ := select_tail hd hg f y
    exact hr'.trans_le (h r hr)
  apply hu.trans_eq
  rw [heightMeasure,← intervalIntegral.integral_of_le ha,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero]

end
end VortexM2.Five
