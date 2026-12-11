import VortexM2.ExactLeaves

namespace VortexM2
open QPoly
noncomputable section

def coeffDiff : List ℚ := List.zipWith (· - ·) oldCoefficients newCoefficients

theorem weighted_sub (old new : List ℚ) (hlen : old.length = new.length) (k : ℕ) (x : ℝ) :
    eval (weightedCheb k (List.zipWith (·-·) old new)) x =
      eval (weightedCheb k old) x - eval (weightedCheb k new) x := by
  induction old generalizing new k with
  | nil => cases new <;> simp [weightedCheb, eval] at *
  | cons a os ih =>
    cases new with
    | nil => simp at hlen
    | cons b ns =>
      have hh : os.length = ns.length := by simpa using hlen
      simp only [List.zipWith_cons_cons, weightedCheb, eval_add, eval_scale, eval_cheb,
        Rat.cast_sub, ih _ hh]
      ring

theorem weighted_append (a b : List ℚ) (k : ℕ) (x : ℝ) :
    eval (weightedCheb k (a++b)) x =
      eval (weightedCheb k a) x + eval (weightedCheb (k+a.length) b) x := by
  induction a generalizing k with
  | nil => simp [weightedCheb, eval]
  | cons v as ih =>
    simp only [List.cons_append, weightedCheb, eval_add, eval_scale, ih, List.length_cons]
    rw [show k+1+as.length = k+(as.length+1) by omega]
    ring

theorem coeffDiff_length : coeffDiff.length = 96 := by rfl

def headDiff : List ℚ := coeffDiff.take 12
def tailDiff : List ℚ := coeffDiff.drop 12

theorem headDiff_length : headDiff.length = 12 := by
  simp [headDiff, coeffDiff_length]

def shortPoly (z : ℝ) : ℝ := z * eval (weightedCheb 0 headDiff) z

theorem diff_eq_short_tail (z : ℝ) :
    centerDiffPoly z = shortPoly z + z * eval (weightedCheb 12 tailDiff) z := by
  have h := weighted_sub oldCoefficients newCoefficients (by rfl) 0 z
  change eval (weightedCheb 0 coeffDiff) z =
      eval (weightedCheb 0 oldCoefficients) z - eval (weightedCheb 0 newCoefficients) z at h
  have hc : headDiff ++ tailDiff = coeffDiff := List.take_append_drop 12 coeffDiff
  rw [← hc, weighted_append, headDiff_length, zero_add] at h
  have ho : eval (weightedCheb 0 oldCoefficients) z = centerPolynomial oldCoefficients z := by
    simpa [centerPolynomial] using eval_weightedCheb 0 oldCoefficients z
  have hn : eval (weightedCheb 0 newCoefficients) z = centerPolynomial newCoefficients z := by
    simpa [centerPolynomial] using eval_weightedCheb 0 newCoefficients z
  rw [ho, hn] at h
  unfold shortPoly centerDiffPoly
  rw [← h]
  ring

theorem weighted_abs_tail (c : List ℚ) (k : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |eval (weightedCheb k c) z| ≤ ((c.map abs).sum : ℚ) := by
  rw [eval_weightedCheb]
  have h := Finset.abs_sum_le_sum_abs
    (fun n => (c.getD n 0 : ℝ) * chebEval (k+n) (2*z-1)) (Finset.range c.length)
  apply h.trans
  rw [← list_abs_sum c, Rat.cast_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have hT := chebEval_abs_le_one (k+n) (by linarith : -1 ≤ 2*z-1) (by linarith : 2*z-1 ≤ 1)
  rw [abs_mul]
  exact_mod_cast (mul_le_of_le_one_right (abs_nonneg (c.getD n 0 : ℝ)) hT)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem tailDiff_norm_bound : (tailDiff.map abs).sum ≤ (1753/25000000000000 : ℚ) := by
  norm_num [tailDiff, coeffDiff, oldCoefficients, newCoefficients, List.zipWith, List.drop,
    List.map, List.sum, abs_eq_max_neg, max_def]

theorem short_poly_error {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |centerDiffPoly z| ≤ |shortPoly z| + z*(1753/25000000000000 : ℝ) := by
  rw [diff_eq_short_tail]
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  rw [abs_mul, abs_of_nonneg hz0]
  apply mul_le_mul_of_nonneg_left _ hz0
  have ht : ((tailDiff.map abs).sum : ℚ) ≤ (1753/25000000000000 : ℚ) := tailDiff_norm_bound
  have ht' : (↑((tailDiff.map abs).sum) : ℝ) ≤ ↑(1753/25000000000000 : ℚ) := Rat.cast_le.mpr ht
  exact (weighted_abs_tail tailDiff 12 hz0 hz1).trans (by simpa only [Rat.cast_div, Rat.cast_ofNat] using ht')

def shortPower : QPoly.P := QPoly.mul [0,1] (weightedFrom headDiff [1] [-1,2])

theorem shortPower_eval (x : ℝ) : eval shortPower x = shortPoly x := by
  have h := weightedFrom_cheb headDiff 0
  rw [show cheb 0 = [1] from rfl, show cheb (0+1) = [-1,2] from rfl] at h
  simp [shortPower, shortPoly, h, eval_mul, eval]

def shortRestricted (a b : ℚ) : QPoly.P := linearComp a (b-a) shortPower

theorem short_interval (a b bound : ℚ) (hab : a < b)
    (h : leafChecks (shortRestricted a b) 12 bound = true) :
    ∀ z : ℝ, (a : ℝ) ≤ z → z ≤ (b : ℝ) → |shortPoly z| ≤ (bound : ℝ) := by
  intro z hz0 hz1
  have hab' : 0 < (b : ℝ)-(a : ℝ) := by exact_mod_cast (sub_pos.mpr hab)
  let t := (z-(a : ℝ))/((b : ℝ)-(a : ℝ))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz0) hab'.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hab').mpr (by linarith)
  have hv := leafChecks_sound _ _ _ h ht0 ht1
  rw [shortRestricted, eval_linearComp, shortPower_eval] at hv
  have ht : (a : ℝ) + t * (↑(b-a : ℚ) : ℝ) = z := by
    rw [Rat.cast_sub]
    dsimp [t]
    field_simp [hab'.ne']
  rw [ht] at hv
  exact hv

end
end VortexM2
#print axioms VortexM2.short_poly_error

#print axioms VortexM2.short_interval
