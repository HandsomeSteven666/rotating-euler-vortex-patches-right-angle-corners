import VortexM2.CrestSeries
import VortexM2.Center34Data

open Set MeasureTheory
namespace VortexM2.Crest
open Ridge BInt
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)

def Valid (bs : List BInt) (cs : List ℚ) : Prop :=
  aligned bs (cs.take 20) = true ∧ (((cs.drop 20).map abs).sum ≤ 7/100000)

instance (bs : List BInt) (cs : List ℚ) : Decidable (Valid bs cs) := by unfold Valid; infer_instance

set_option maxHeartbeats 0 in
theorem valid2 : Valid coeff2 newCoefficients := by decide +kernel

set_option maxHeartbeats 0 in
theorem valid3 : Valid coeff3 Low.c3 := by decide +kernel

variable {bs : List BInt} {cs : List ℚ}

theorem amp_le (hs : s ∈ Ioc 0 Real.pi) : |centerA s| ≤ 2 := by
  have hh : 0 ≤ 1 - s/(2*Real.pi) := sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (by linarith only [Real.pi_pos,hs.2]))
  rw [centerA,abs_of_nonneg (mul_nonneg hs.1.le hh)]
  have h : s*(1-s/(2*Real.pi)) ≤ Real.pi/2 := by
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [sq_nonneg (Real.pi-s)]
  exact h.trans (by linarith [Real.pi_lt_four])

theorem tail_error (h : Valid bs cs) (hs : s ∈ Ioc 0 Real.pi) :
    |candidateProfile cs s - candidateProfile (cs.take 20) s| ≤ 14/100000 := by
  obtain ⟨ha,hb⟩ := centerZ_range hs.1 hs.2
  have ht := (weighted_abs_tail (cs.drop 20) (cs.take 20).length ha.le hb).trans
    (Rat.cast_le (K := ℝ) |>.mpr h.2)
  have he (a : List ℚ) :
      QPoly.eval (QPoly.weightedCheb 0 a) (centerZ s) = centerPolynomial a (centerZ s) := by
    rw [QPoly.eval_weightedCheb]
    simp [centerPolynomial]
  have hh := weighted_append (cs.take 20) (cs.drop 20) 0 (centerZ s)
  rw [List.take_append_drop,he,he,zero_add] at hh
  have hy : |centerPolynomial cs (centerZ s) - centerPolynomial (cs.take 20) (centerZ s)| ≤
      7/100000 := by
    rw [hh,add_sub_cancel_left]
    push_cast at ht
    exact ht
  rw [candidateProfile,candidateProfile,← mul_sub,sub_sub_sub_cancel_left,
    ← mul_sub,abs_mul,abs_mul,abs_of_pos ha,abs_sub_comm]
  refine (mul_le_mul (amp_le hs) ((mul_le_of_le_one_left (abs_nonneg _) hb).trans hy)
    (mul_nonneg ha.le (abs_nonneg _)) (by norm_num)).trans ?_
  norm_num

theorem wide_ok (hp : Params i) (hc : Valid bs cs) (hi : i ∈ Ioc 0 128)
    (he : (evaluate bs i).2 = true) (hu : pad ≤ (evaluate bs i).1.lo)
    (hy : |y - candidateProfile cs (node i)| ≤ 1/1000000) :
    (wide bs i).Encloses y := by
  refine encloses_widen_real (evaluate_ok hp hc.1 he) ?_ hu
  refine (abs_sub_le y (candidateProfile cs (node i)) _).trans
    ((add_le_add hy (tail_error hc (range_node hi))).trans ?_)
  norm_num [pad,BScale]

end
end VortexM2.Crest
