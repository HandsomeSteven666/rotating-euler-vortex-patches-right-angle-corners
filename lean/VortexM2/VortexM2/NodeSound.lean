import VortexM2.NodeAngle
import VortexM2.PanelSound

namespace VortexM2.Nodes
open RootGrid Finset TracePanel
noncomputable section

def Encloses (s : Samples) (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ i < n, |(10:ℝ)^23 * f (node n i) - mid s i| ≤ rad s i

variable {s : Samples} {n : ℕ} {f : ℝ → ℝ}
local notation "P" => table tables n

theorem product_error {x y : ℝ} {m a : ℤ} {r : ℕ}
    (hx : |(10:ℝ)^23*x - m| ≤ r) (hy : |(10:ℝ)^16*y - a| ≤ 10^10) :
    |(10:ℝ)^39 * (x*y) - m*a| ≤
      ((m.natAbs:ℝ)+r)*10000000000 + r*(a.natAbs:ℝ) := by
  have h : |(10:ℝ)^23*x| ≤ (m.natAbs:ℝ) + r := by
    rw [cast_abs]
    have hh := abs_sub_abs_le_abs_sub ((10:ℝ)^23*x) m
    linarith
  have h1 := mul_le_mul h hy (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right hx (abs_nonneg (a:ℝ))
  rw [← abs_mul,abs_le] at h1 h2
  rw [abs_le,cast_abs a]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

theorem sum_error (hn : Supported n) (hf : Encloses s n f) (k j : ℕ) (hj : j ≤ n) :
    |(10:ℝ)^39 * ∑ i ∈ range j, f (node n i) * chebEval k (node n i) - dot P s n k j| ≤
      (cost s j:ℝ) + spread P s n k j := by
  induction j with
  | zero => simp [dot,cost,spread]
  | succ j ih =>
    have hj' : j < n := hj
    have hp := product_error (hf _ hj') (cos_idx hn k j)
    have ht := (abs_add_le _ _).trans (add_le_add (ih hj'.le) hp)
    rw [sum_range_succ,dot,cost,spread]
    push_cast
    convert ht using 1
    · congr 1; ring
    · ring

theorem coefficient (hn : Supported n) (hf : Encloses s n f) {k c : ℕ}
    (h : checkOne P s n k c = true) : |coeff n f k| ≤ (c:ℝ) / 10^19 := by
  have he := sum_error hn hf k n le_rfl
  have hs := (abs_sub_abs_le_abs_sub _ _).trans he
  simp only [checkOne,decide_eq_true_eq] at h
  have hn0 : 0 < (n:ℝ) := by rcases hn with rfl|rfl|rfl <;> norm_num
  let S := ∑ j ∈ range n, f (node n j) * chebEval k (node n j)
  have hh : (if k=0 then (1:ℝ) else 2) *
      (|(dot P s n k n:ℝ)| + ((cost s n:ℝ)+spread P s n k n)) ≤
       (c:ℝ)*n*100000000000000000000 := by
    rw [← cast_abs]
    split_ifs at h ⊢ <;> exact_mod_cast h
  change |(if k=0 then 1 else 2)/(n:ℝ) * S| ≤ _
  change |(10:ℝ)^39 * S| - _ ≤ _ at hs
  rw [abs_mul,abs_of_pos (by positivity : 0 < (10:ℝ)^39)] at hs
  rw [abs_mul,abs_div,abs_of_pos hn0,div_mul_eq_mul_div,
    div_le_div_iff₀ hn0 (by positivity)]
  split_ifs at hh ⊢ <;> norm_num <;> linarith only [hs,hh]

theorem from_list (hn : Supported n) (hf : Encloses s n f) {v : List ℕ} {k : ℕ}
    (h : checkList P s n k v = true) (i : ℕ) (hi : i < v.length) :
    |coeff n f (k+i)| ≤ (v.getD i 0:ℝ) / 10^19 := by
  induction v generalizing k i with
  | nil => simp at hi
  | cons c v ih =>
    rw [checkList,Bool.and_eq_true] at h
    cases i with
    | zero => simpa only [add_zero,List.getD_cons_zero] using coefficient hn hf h.1
    | succ i =>
      rw [List.getD_cons_succ,show k+i.succ=k+1+i by omega]
      exact ih h.2 i (by simpa using hi)

theorem targets {v : List ℕ} (h : valid tables s v = true)
    (hf : Encloses s v.length f) : Targets v f := by
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  have hn : Supported v.length := by unfold Supported; tauto
  intro i hi
  simpa only [zero_add] using from_list hn hf h.2 i hi

#print axioms targets
end
end VortexM2.Nodes
