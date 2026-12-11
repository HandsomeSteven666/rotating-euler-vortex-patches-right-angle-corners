import VortexM2.ChebDerivativeBounds

namespace VortexM2
namespace QPoly

def derivRec : P → P
  | [] => []
  | _::as => add as (0::derivRec as)

theorem eval_hasDerivAt (p : P) (x : ℝ) :
    HasDerivAt (eval p) (eval (derivRec p) x) x := by
  induction p with
  | nil => simpa only [eval,derivRec] using hasDerivAt_const (x:=x) (0:ℝ)
  | cons a as ih =>
    have h := (hasDerivAt_const (x:=x) (a:ℝ)).add ((hasDerivAt_id x).mul ih)
    convert h using 1
    simp only [derivRec,eval_add,eval,Rat.cast_zero,zero_add,id,one_mul]

def shortMonoCoeffs : List ℚ := newCoefficients.take 16
def shortMonoProfile : P := weightedFrom shortMonoCoeffs [1] [-1,2]
def shortMonoFactor : P :=
  add [1] (scale (-1) (add (0::shortMonoProfile)
    (add (0::0::shortMonoProfile) (0::0::0::derivRec shortMonoProfile))))

theorem shortMonoProfile_eval (x : ℝ) : eval shortMonoProfile x = centerPolynomial shortMonoCoeffs x := by
  unfold shortMonoProfile
  have H := weightedFrom_cheb shortMonoCoeffs 0
  rw [show cheb 0 = [1] from rfl,show cheb (0+1) = [-1,2] from rfl] at H
  rw [H,eval_weightedCheb]
  simp [centerPolynomial]

def lowerCheckShort (p : P) (n : ℕ) (y : ℚ) : Bool :=
  (p.length == n+1) && (List.range (n+1)).all (fun j => decide (y ≤ bernCoeff p n j))

theorem lowerCheckShort_sound (p : P) (n : ℕ) (y : ℚ) (hc : lowerCheckShort p n y = true)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (y : ℝ) ≤ eval p t := by
  have hh := Bool.and_eq_true_iff.mp hc
  have hn : p.length=n+1 := beq_iff_eq.mp hh.1
  have hl (j : ℕ) (hj : j<n+1) : (y:ℝ) ≤ (bernCoeff p n j : ℝ) := by
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hh.2 j (List.mem_range.mpr hj))
  have hw :
      (Finset.range (n+1)).sum (fun j => (bernCoeff p n j : ℝ)*bernBasis n j t) = eval p t := by
    simp only [bernCoeff_cast,power_combination_in_bernstein,eval_eq_sum,hn]
  calc
    (y:ℝ) = (y:ℝ)*(Finset.range (n+1)).sum (fun j => bernBasis n j t) := by rw [bernBasis_sum,mul_one]
    _ = (Finset.range (n+1)).sum (fun j => (y:ℝ)*bernBasis n j t) := Finset.mul_sum ..
    _ ≤ (Finset.range (n+1)).sum (fun j => (bernCoeff p n j : ℝ)*bernBasis n j t) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (hl j (Finset.mem_range.mp hj)) (bernBasis_nonneg n j ht0 ht1)
    _ = eval p t := hw

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem short_mono_leaf0 :
    lowerCheckShort (linearComp 0 (1/2) shortMonoFactor) 18 (1/2) = true := by
  decide +kernel

end QPoly
end VortexM2
