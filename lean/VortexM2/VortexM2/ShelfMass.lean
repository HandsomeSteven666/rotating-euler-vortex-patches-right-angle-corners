import VortexM2.ShelfWeight

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Axis
open Scalar
theorem mass2 (hd : d ∈ Region 2) :
    (159/100*endpointWeight d-931/100)*d ≤ total 2 old d := by
  have hx : d ∈ Ceiling.Zone := ⟨hd.1,by linarith [(tiny hd).2]⟩
  have hp := hd.1
  have h0 : 0 < 2*d := by positivity
  have ha : 2*d ≤ 1/4 := by linarith [hx.2]
  have hb : (1:ℝ)/4 ≤ Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨ik,ek⟩ := Ceiling.base_int hx
  obtain ⟨ia,ea⟩ := Tip.onPhase le_rfl h0.le (ha.trans hb) (Ceiling.price_cusp hp).1
  obtain ⟨ib,eb⟩ := Tip.onPhase h0.le ha hb (Ceiling.price_middle hx).1
  have hi : Integrable (Ceiling.minor d) phaseMeasure := (ik.add'' ia).add ib
  refine le_trans ?_ (integral_mono_ae hi (Ceiling.full_int (Ceiling.phase hx))
    ((regular_ae d).mono fun _ hs => Ceiling.point hx hs))
  unfold Ceiling.minor
  rw [integral_add (ik.add'' ia) ib,integral_add ik ia,ea,eb,(Ceiling.price_cusp hp).2]
  have ht : d ≤ old d := Ceiling.short ⟨hp,by linarith [hx.2]⟩
  have hq : 0 ≤ 159/100*Ceiling.W d-16375/10000 := by linarith only [Ceiling.W_min hx]
  linarith only [ek,(Ceiling.price_middle hx).2,mul_le_mul_of_nonneg_left ht hq,
    mul_le_mul_of_nonneg_left (Ceiling.W_shift hx) hp.le,
    hp,ht]

theorem mass3 (hf : Ridge.Data Solo.F) (hd : d ∈ Region 3) :
    (194/100*endpointWeight d-5)*d ≤ total 3 Solo.F d := by
  have hx : d ∈ LongArc.Domain := ⟨hd.1,by linarith [(tiny hd).2]⟩
  have he : (194/100*endpointWeight d-5) ≤
      LongArc.coeff (449/1000) (9/5) (754/1000) (18/100) d := by
    have hb : 283/100 ≤ LongArc.baseCoeff (449/1000) (9/5) (754/1000) := by
      unfold LongArc.baseCoeff
      linarith only [Real.pi_gt_d4,mul_le_mul_of_nonneg_left Real.pi_lt_d4.le Real.pi_pos.le]
    unfold LongArc.coeff LongArc.cuspCoeff LongArc.tailCoeff
    linarith only [hb]
  obtain ⟨hi,hu⟩ := LongArc.total (18/100) (by norm_num : (0:ℝ) ≤ 449/1000)
    (by norm_num : (0:ℝ) ≤ 9/5) (by norm_num : (0:ℝ) ≤ 754/1000) hx
  refine (le_trans (by linarith only [mul_le_mul_of_nonneg_right he hd.1.le] :
    (194/100*endpointWeight d-5)*d ≤ LongArc.coeff (449/1000) (9/5) (754/1000) (18/100) d*d) hu).trans
    (integral_mono_ae hi (hf.int 3 (Ioc_subset_Icc_self (Ceiling.phase hx))) ?_)
  filter_upwards [regular_ae d] with s hs
  exact LongArc.point (by decide) Arc.shape3 (by norm_num) LongArc.peak3 LongArc.three_line hx hs

end
end VortexM2.Shelf
