import VortexM2.ChebyshevAnalyticTail
import VortexM2.Gauss32ErrorInterface

open Set Polynomial Finset MeasureTheory
namespace VortexM2

noncomputable def unitShiftChebP : ℕ→ℝ[X]
  | 0 => 1
  | 1 => C 2*X-C 1
  | n+2 => C 2*(C 2*X-C 1)*unitShiftChebP (n+1)-unitShiftChebP n

theorem unitShiftChebP_ev (n : ℕ) (s : ℝ) :
    (unitShiftChebP n).eval s = chebEval n (2*s-1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [unitShiftChebP,chebEval]
  | one => simp [unitShiftChebP,chebEval]
  | more n h0 h1 => simp [unitShiftChebP,chebEval,h0,h1]

theorem unitShiftChebP_degree (n : ℕ) : (unitShiftChebP n).natDegree≤n := by
  have hL : (C (2:ℝ)*X-C 1).natDegree≤1 := by
    have h := natDegree_sub_le (C (2:ℝ)*X) (C 1)
    exact h.trans (max_le
      (by simp)
      (by simp))
  induction n using Nat.twoStepInduction with
  | zero => simp [unitShiftChebP]
  | one => exact hL
  | more n h0 h1 =>
    unfold unitShiftChebP
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · have h₂ := natDegree_C_mul_le (2:ℝ) (C 2*X-C 1)
      have h₃ := natDegree_mul_le (p:= C 2*(C (2:ℝ)*X-C 1)) (q:=unitShiftChebP (n+1))
      omega
    · omega

noncomputable def gaussChebTrunc (F : ℂ→ℂ) : ℝ[X] :=
  C (chebRealCoeff F 0)+(Finset.range 63).sum
    (fun n => C (2*chebRealCoeff F (n+1))*unitShiftChebP (n+1))

theorem gaussChebTrunc_degree (F : ℂ→ℂ) : (gaussChebTrunc F).natDegree < 64 := by
  unfold gaussChebTrunc
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  simp only [natDegree_C,zero_le,max_eq_right]
  have h : ((Finset.range 63).sum (fun n => C (2*chebRealCoeff F (n+1))*unitShiftChebP (n+1))).natDegree≤63 := by
    apply natDegree_sum_le_of_forall_le
    intro n hn
    exact (natDegree_C_mul_le _ _).trans ((unitShiftChebP_degree _).trans (Finset.mem_range.mp hn))
  exact h.trans_lt (by norm_num)

theorem gauss32_analytic_error {F : ℂ→ℂ} {M : ℝ}
    (ha : AnalyticOnNhd ℂ (joukowskiPull F) unitAnnulus)
    (hM : ∀ z∈unitAnnulus, ‖joukowskiPull F z‖≤M)
    (hf : IntervalIntegrable (fun s : ℝ => (F ((2*s-1:ℝ):ℂ)).re) volume 0 1) :
    |(∫ s in (0:ℝ)..1, (F ((2*s-1:ℝ):ℂ)).re)-
      (∑ i : Fin 32, gauss32Weight i*(F ((2*gauss32Node i-1:ℝ):ℂ)).re)| ≤ (8/2^64)*M := by
  let a (s : ℝ) (k : ℕ) := 2*chebRealCoeff F (k+64)*chebEval (k+64) (2*s-1)
  have hM0 : 0≤M := (norm_nonneg _).trans
    (hM 1 (unitAnnulus_mem_of_norm (by norm_num) (by norm_num)))
  have hTerm (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (n : ℕ) :
      ‖2*chebRealCoeff F n*chebEval n (2*s-1)‖ ≤ (2*M)*(1/2:ℝ)^n := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hb := chebEval_abs_le_one n (by linarith [hs.1] : -1≤2*s-1) (by linarith [hs.2])
    have hc := mul_le_mul (chebRealCoeff_bound ha hM n) hb (abs_nonneg _) (by positivity)
    linarith only [hc]
  refine gauss32_radius_two_error hf (gaussChebTrunc_degree F) (a:=a) ?_ (fun s hs k => by rw [Nat.add_comm 64 k]; exact hTerm s hs (k+64))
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

#print axioms gauss32_analytic_error
end VortexM2
