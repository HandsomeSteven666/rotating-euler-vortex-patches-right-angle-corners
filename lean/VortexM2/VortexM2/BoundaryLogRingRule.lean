import VortexM2.BoundaryLogAnnular

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

open Polynomial Finset

theorem annular_gauss {F : ℂ→ℂ} {M : ℝ}
    (hr : 2 ≤ R) (hring : AnalyticOnNhd ℂ (joukowskiPull F) (ringDomain R))
    (hbound : ∀ z∈(ringDomain R), ‖joukowskiPull F z‖≤M)
    (hf : IntervalIntegrable (fun s : ℝ => (F ((2*s-1:ℝ):ℂ)).re) volume 0 1) :
    |(∫ s in (0:ℝ)..1, (F ((2*s-1:ℝ):ℂ)).re)-
      (∑ i : Fin 32, gauss32Weight i*(F ((2*gauss32Node i-1:ℝ):ℂ)).re)| ≤ (8/R^64)*M := by
  have ha : AnalyticOnNhd ℂ (joukowskiPull F) unitAnnulus :=
    fun z hz => hring z (ring_subset hr hz)
  have hM : ∀ z ∈ unitAnnulus, ‖joukowskiPull F z‖ ≤ M :=
    fun z hz => hbound z (ring_subset hr hz)
  let a (s : ℝ) (k : ℕ) := 2*chebRealCoeff F (k+64)*chebEval (k+64) (2*s-1)
  have hM0 : 0≤M := (norm_nonneg _).trans
    (hM 1 (unitAnnulus_mem_of_norm (by norm_num) (by norm_num)))
  have hTerm (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (n : ℕ) :
      ‖2*chebRealCoeff F n*chebEval n (2*s-1)‖ ≤ (2*M)*(1/2:ℝ)^n := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hb := chebEval_abs_le_one n (by linarith [hs.1] : -1≤2*s-1) (by linarith [hs.2])
    have hc := mul_le_mul (chebRealCoeff_bound ha hM n) hb (abs_nonneg _) (by positivity)
    linarith only [hc]
  have hp : 0 < R := by linarith only [hr]
  have hbnd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (k : ℕ) :
      ‖a s k‖ ≤ 2*(M*(2/R)^64)*(1/2:ℝ)^(64+k) := by
    have hb := chebEval_abs_le_one (k+64) (by linarith [hs.1] : -1≤2*s-1) (by linarith [hs.2])
    have hc := mul_le_mul (coeff_ring hr hring hbound (k+64)) hb (abs_nonneg _) (by positivity)
    unfold a
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
    refine (mul_le_mul_of_nonneg_left hc (by norm_num)).trans ?_
    rw [mul_one,Nat.add_comm k 64,pow_add,pow_add]
    have hq := pow_le_pow_left₀ (by positivity : 0 ≤ 1/R) (one_div_le_one_div_of_le (by norm_num) hr) k
    rw [← mul_assoc,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*M*(1/R)^64 by positivity)).trans_eq (by
      simp only [div_pow];ring)
  rw [show 8/R^64*M = (8/2^64)*(M*(2/R)^64) by rw [div_pow];ring]
  refine gauss32_radius_two_error hf (gaussChebTrunc_degree F) (a:=a) ?_ hbnd
  intro s hs
  let b := fun n : ℕ => 2*chebRealCoeff F (n+1)*chebEval (n+1) (2*s-1)
  have hb : Summable b := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hTerm s hs (n+1))
    simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left (2*M*(1/2))
  have hss := joukowski_cheb_real_series ha hM (x:=2*s-1) ⟨by linarith [hs.1],by linarith [hs.2]⟩
  change _ = chebRealCoeff F 0 +∑' n,b n at hss
  rw [← hb.sum_add_tsum_nat_add 63] at hss
  rw [hss]
  unfold gaussChebTrunc
  simp only [eval_add,eval_C,eval_finset_sum,eval_mul,unitShiftChebP_ev]
  have hi (k : ℕ) : b (k+63) = a s k := by
    dsimp only [b,a]
  simp_rw [hi]
  change chebRealCoeff F 0+((∑ i∈Finset.range 63,b i)+∑' k,a s k)-
    (chebRealCoeff F 0+∑ i∈Finset.range 63,b i)=_
  ring

end
end VortexM2.BoundaryLog
