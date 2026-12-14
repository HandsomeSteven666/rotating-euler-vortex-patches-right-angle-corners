import VortexM2.NodeSeed
import VortexM2.RootInterpolation

/-! Certify all cosine entries by balanced angle addition. Only the first
angle of each grid needs an actual Taylor evaluation. -/
namespace VortexM2.Nodes
open RootGrid
noncomputable section

theorem getAngle {p i n : ℕ} (h : allAngles p n = true) (hi : i < n) : testAngle p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allAngles,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
    · exact h.1
    exact ih h.2 he

theorem cast_abs (x : ℤ) : (x.natAbs:ℝ) = |(x:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem combine {x y : ℝ} {X Y D V : ℤ} {a b c e : ℕ}
    (hx : |(10:ℝ)^16*Real.cos x - X| ≤ a)
    (hy : |(10:ℝ)^16*Real.cos y - Y| ≤ b)
    (hd : |(10:ℝ)^16*Real.cos (y-x) - D| ≤ c)
    (hX : X.natAbs ≤ 10000000000000000)
    (he : (2*X*Y - (V + D)*10000000000000000).natAbs ≤ 40000000000000000)
    (hb : 2*(a+b) + c + 4 ≤ e) :
    |(10:ℝ)^16*Real.cos (x+y) - V| ≤ e := by
  have hX' : |(X:ℝ)| ≤ 10000000000000000 := by rw [← cast_abs]; exact_mod_cast hX
  have he' : |2*(X:ℝ)*Y - (V + (D:ℝ))*10000000000000000| ≤ 40000000000000000 := by
    have hh := (show ((2*X*Y - (V + D)*10000000000000000).natAbs:ℝ) ≤
      40000000000000000 by exact_mod_cast he)
    rw [cast_abs] at hh
    push_cast at hh
    exact hh
  have hb' : 2*((a:ℝ)+b)+c+4 ≤ e := by exact_mod_cast hb
  have h1 := mul_le_mul hx (Real.abs_cos_le_one y) (abs_nonneg _) (Nat.cast_nonneg _)
  have h2 := mul_le_mul hX' hy (abs_nonneg _) (by norm_num)
  rw [← abs_mul,mul_one,abs_le] at h1
  rw [← abs_mul,abs_le] at h2
  rw [Real.cos_sub,abs_le] at hd
  rw [abs_le] at he'
  rw [Real.cos_add,abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,hd.1,hd.2,he'.1,he'.2,hb']

theorem angle_error {n : ℕ} (hn : Supported n) (i : ℕ) (hi : i < 4*n) :
    |(10:ℝ)^16 * Real.cos (i * angle n) - cosine (table tables n) i| ≤ err i := by
  obtain ⟨h0,h1,hc⟩ := base hn
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hs : i < 2
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · norm_num [h0,err]
      · simpa [err] using h1
    let j := i/2
    let k := i-j
    have hj : j < i := by unfold j; omega
    have hk : k < i := by unfold k j; omega
    have hjk : j ≤ k := by unfold k j; omega
    have hu := getAngle hc hi
    have hv := getAngle hc (hj.trans hi)
    simp only [testAngle,decide_eq_true_eq] at hu hv
    obtain ⟨he,hb⟩ := hu.2.2 (by omega)
    have hh := ih (k-j) (by omega) (by omega)
    rw [Nat.cast_sub hjk,sub_mul] at hh
    have heq : (i:ℝ) * angle n = j * angle n + k * angle n := by
      rw [← add_mul,← Nat.cast_add,show j+k=i by omega]
    rw [heq]
    exact combine (ih j hj (hj.trans hi)) (ih k hk (hk.trans hi)) hh hv.1 he hb

theorem cos_idx {n : ℕ} (hn : Supported n) (k i : ℕ) :
    |(10:ℝ)^16 * chebEval k (node n i) - cosine (table tables n) (idx n k i)| ≤ 10^10 := by
  have hn0 : 0 < n := by rcases hn with rfl|rfl|rfl <;> decide
  have hi : idx n k i < 4*n := Nat.mod_lt _ (by omega)
  have he := getAngle (base hn).2.2 hi
  simp only [testAngle,decide_eq_true_eq] at he
  have h : (k:ℝ) * theta n i = idx n k i * angle n +
      (↑(k*(2*i+1)/(4*n):ℕ):ℝ) * (2 * Real.pi) := by
    have hq : (idx n k i : ℝ) + 4*n*↑(k*(2*i+1)/(4*n):ℕ) = k*(2*(i:ℝ)+1) := by
      exact_mod_cast Nat.mod_add_div (k*(2*i+1)) (4*n)
    unfold angle theta
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hn0
    field_simp
    linear_combination -Real.pi * hq
  rw [node,chebEval_cos,h,Real.cos_add_nat_mul_two_pi]
  exact (angle_error hn _ hi).trans (by norm_num; exact_mod_cast he.2.1)

#print axioms cos_idx
end
end VortexM2.Nodes
