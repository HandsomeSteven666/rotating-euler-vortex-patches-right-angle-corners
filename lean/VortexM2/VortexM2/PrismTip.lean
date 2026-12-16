import VortexM2.PrismEnvelope
import VortexM2.ExchangeOperators

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Sector
open Margin (w)
open Exchange (cut corner)
variable {M A : ℝ}

theorem Order.profile (h : Order m F) (hf : Continuous F) (hc : ContinuousOn P (Icc 0 Real.pi))
    (hp : Fold.Size P A) (hs : s ∈ Ioc 0 Real.pi) (hδ : δ ∈ Icc (1/32768:ℝ) (1/1024))
    (hd : s ≤ δ) (ha : ∀ t ∈ Ioc (0:ℝ) Real.pi, |P t| ≤ M) :
    |Exchange.profile m F P s| ≤ 128*δ*M*Real.pi+101/25*A+2*δ*M*(Real.pi*meanNorm m/100) := by
  obtain ⟨hi,he⟩ := h.payment hs hp ((abs_nonneg _).trans (ha _ hs)) (hs.1.le.trans hd)
  have hj : Integrable (Exchange.kernel m F P (cut m) (corner m) s) phaseMeasure :=
    (Exchange.kernel_cont m hf hc s).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hv := norm_integral_le_integral_norm (μ:=phaseMeasure)
    (Exchange.kernel m F P (cut m) (corner m) s)
  simp only [Real.norm_eq_abs] at hv
  exact hv.trans ((integral_mono_ae hj.abs hi
    ((regular_ae s).mono fun _ ht => h.pointwise hs ht.1 hδ hd (ha _ hs) (ha _ ht.1))).trans he)

theorem solo_ratio (ht : t ∈ Ioc 0 Real.pi) : |Solo.ratio t| ≤ 10 := by
  have hp := ht.1
  rw [Solo.ratio,abs_div,abs_of_pos (show 0 < 11*(t+1/4)^2 by positivity),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith only [hp,sq_nonneg t]

theorem tip_two (i : Dozen.Id) (hs : s ∈ Ioc 0 (1/32768)) : |Dozen.q i s| ≤ 256 := by
  have hh : s ∈ Ioc 0 Real.pi := ⟨hs.1,hs.2.trans (by linarith only [Real.pi_gt_three])⟩
  have he := two.profile (clampedCandidate_continuous oldCoefficients) (Dozen.ratio_cont i)
    (Fold.size2 i) hh (by constructor <;> norm_num) hs.2 (fun _ ht => (Exchange.ratio_cap i ht).1)
  rw [← sub_zero (Dozen.q i s)]
  refine (abs_sub_le _ (Exchange.profile 2 Scalar.old (Dozen.ratio i) s) 0).trans ?_
  rw [sub_zero]
  refine (add_le_add (Exchange.bias_two i hh) he).trans ?_
  norm_num [meanNorm]
  linarith only [Real.pi_lt_d2]
  
theorem tip_three (hs : s ∈ Ioc 0 (1/1536)) : |Solo.q s| ≤ 12 := by
  have hh : s ∈ Ioc 0 Real.pi := ⟨hs.1,hs.2.trans (by linarith only [Real.pi_gt_three])⟩
  have he := three.profile Solo.profile_F.cont Exchange.solo_cont Fold.size3 hh
    (by constructor <;> norm_num) hs.2 (fun _ ht => solo_ratio ht)
  rw [← sub_zero (Solo.q s)]
  refine (abs_sub_le _ (Exchange.profile 3 Solo.F Solo.ratio s) 0).trans ?_
  rw [sub_zero]
  refine (add_le_add (Exchange.bias_three hh) he).trans ?_
  norm_num [meanNorm]
  linarith only [Real.pi_lt_d2]

theorem tip_prices :
    (1/32768:ℝ)*256 = 1/128 ∧ (1/1536:ℝ)*12 = 1/128 := by norm_num

end
end VortexM2.Prism
