import VortexM2.ChebyshevAnalyticTail

/-! Chebyshev interpolation at roots. Orthogonality follows by telescoping
sines. Frequencies beyond the sample count fold back with a sign. -/
namespace VortexM2.RootGrid
open Finset Set
noncomputable section

def theta (n j : ℕ) : ℝ := (2*j+1)*Real.pi/(2*n)
def node (n j : ℕ) : ℝ := Real.cos (theta n j)
def coeff (n : ℕ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (if k = 0 then 1 else 2) / (n:ℝ) *
    ∑ j ∈ range n, f (node n j) * chebEval k (node n j)

def interp (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ range n, coeff n f k * chebEval k x

theorem node_mem (n j : ℕ) : node n j ∈ Icc (-1:ℝ) 1 :=
  ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩

private theorem cos_sum {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hlt : k < 2*n) :
    (∑ j ∈ range n, Real.cos (k * theta n j)) = 0 := by
  let u : ℝ := k * Real.pi / (2*n)
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₀ : 0 < u := by unfold u; positivity
  have h₁ : u < Real.pi := by
    have ht : (k : ℝ) < 2*n := by exact_mod_cast hlt
    unfold u
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<2*n)).mpr
    nlinarith [mul_lt_mul_of_pos_right ht Real.pi_pos]
  have hu := Real.sin_pos_of_pos_of_lt_pi h₀ h₁
  let f := fun j : ℕ => Real.sin (2*j*u)
  have aux (j : ℕ) : 2 * Real.sin u * Real.cos (k*theta n j) = f (j+1) - f j := by
    have he : k*theta n j = (2*j+1)*u := by unfold theta u; ring
    unfold f
    rw [he,show (2:ℝ)*↑(j+1 : ℕ)*u = (2*j+1)*u+u by push_cast; ring,
      show (2:ℝ)*j*u = (2*j+1)*u-u by ring, Real.sin_add,Real.sin_sub]
    ring
  apply mul_left_cancel₀ (show 2 * Real.sin u ≠ 0 by positivity)
  rw [mul_zero, Finset.mul_sum]
  simp_rw [aux]
  rw [sum_range_sub f]
  have hf : f n = 0 := by
    have e : 2*n*u = k*Real.pi := by unfold u; field_simp
    unfold f
    rw [e,Real.sin_nat_mul_pi]
  simp [hf,show f 0 = 0 by simp [f]]

private theorem offdiag {n l k : ℕ} (hn : 0 < n) (hl : l < k) (hk : k < n) :
    (∑ j ∈ range n, chebEval k (node n j) * chebEval l (node n j)) = 0 := by
  have hi := cos_sum (k := k+l) hn (by omega) (by omega)
  have hd := cos_sum (k := k-l) hn (by omega) (by omega)
  have hsum : 2 * (∑ j ∈ range n, chebEval k (node n j) * chebEval l (node n j)) =
      (∑ j ∈ range n, Real.cos ((k+l:ℕ)*theta n j)) +
      ∑ j ∈ range n, Real.cos ((k-l:ℕ)*theta n j) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [node,chebEval_cos,chebEval_cos,Nat.cast_add,Nat.cast_sub hl.le,add_mul,sub_mul,
      Real.cos_add,Real.cos_sub]
    ring
  linarith

private theorem coeff_T {n m k : ℕ} (hm : m < n) (hk : k < n) :
    coeff n (chebEval m) k = if k = m then 1 else 0 := by
  have hn : 0 < n := by omega
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [coeff]
  by_cases hkm : k = m
  · rw [if_pos hkm]
    subst k
    by_cases h : m = 0
    · subst m
      simp [chebEval,hp.ne']
    have hcos := cos_sum (k := 2*m) hn (by omega) (by omega)
    have hs : (∑ j ∈ range n, chebEval m (node n j) * chebEval m (node n j)) =
        (∑ j ∈ range n, (Real.cos ((2*m:ℕ)*theta n j) + 1)) / 2 := by
      apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
      rw [Finset.sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [node,chebEval_cos,Nat.cast_mul,Nat.cast_ofNat,mul_assoc (2:ℝ),Real.cos_two_mul]
      ring
    rw [hs,sum_add_distrib,hcos,if_neg h]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one,zero_add]
    field_simp
  · rw [if_neg hkm]
    have hzero : (∑ j ∈ range n, chebEval m (node n j) * chebEval k (node n j)) = 0 := by
      rcases lt_or_gt_of_ne hkm with hlt | hgt
      · exact offdiag hn hlt hm
      · simpa only [mul_comm] using offdiag hn hgt hk
    rw [hzero,mul_zero]

theorem exact_low {n m : ℕ} (hm : m < n) (x : ℝ) :
    interp n (chebEval m) x = chebEval m x := by
  unfold interp
  rw [sum_eq_single_of_mem m (mem_range.mpr hm)]
  · rw [coeff_T hm hm,if_pos rfl,one_mul]
  · intro k hk hne
    rw [coeff_T hm (mem_range.mp hk),if_neg hne,zero_mul]

theorem interp_neg {n : ℕ} {f g : ℝ → ℝ} (h : ∀ j, f (node n j) = -g (node n j)) (x : ℝ) :
    interp n f x = -interp n g x := by
  simp only [interp,coeff,h,neg_mul,sum_neg_distrib,mul_neg]

theorem alias_bound {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (m : ℕ) :
    |interp n (chebEval m) x| ≤ 1 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have cycle (j : ℕ) : ((2*n:ℕ):ℝ)*theta n j = Real.pi + j*(2*Real.pi) := by
    unfold theta
    push_cast
    field_simp
    ring
  have reflect (j r : ℕ) :
      Real.cos (((2*n:ℕ):ℝ)*theta n j - r*theta n j) = -Real.cos (r*theta n j) := by
    rw [cycle,show Real.pi + j*(2*Real.pi) - r*theta n j =
      -((r:ℝ)*theta n j) + Real.pi + j*(2*Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi,Real.cos_add_pi,Real.cos_neg]
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hlo : m < n
    · rw [exact_low hlo]
      exact chebEval_abs_le_one m hx.1 hx.2
    by_cases hhi : m < 2*n
    · have neg : interp n (chebEval m) x = -interp n (chebEval (2*n-m)) x := by
        apply interp_neg
        intro j
        rw [node,chebEval_cos,chebEval_cos,Nat.cast_sub hhi.le,sub_mul,reflect,neg_neg]
      by_cases he : m = n
      · rw [show 2*n-m=m by omega] at neg
        rw [show interp n (chebEval m) x = 0 by linarith,abs_zero]; norm_num
      rw [neg,abs_neg]
      exact ih _ (by omega)
    · have neg : interp n (chebEval m) x = -interp n (chebEval (m-2*n)) x := by
        apply interp_neg
        intro j
        rw [node,chebEval_cos,chebEval_cos,Nat.cast_sub (le_of_not_gt hhi),sub_mul,
          ← neg_sub,Real.cos_neg,reflect,neg_neg]
      rw [neg,abs_neg]
      exact ih _ (by omega)

#print axioms exact_low
#print axioms alias_bound
end
end VortexM2.RootGrid
