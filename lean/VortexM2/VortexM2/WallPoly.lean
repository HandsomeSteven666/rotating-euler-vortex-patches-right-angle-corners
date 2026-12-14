import VortexM2.WallKernel
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Set
namespace VortexM2.Wall
noncomputable section

def val : Poly → ℝ → ℝ
  | [], _ => 0
  | x::p, z => (x:ℝ) + z*val p z

theorem sum_val (p q : Poly) (z : ℝ) : val (add p q) z = val p z + val q z := by
  induction p generalizing q with
  | nil => simp [val, add]
  | cons x p ih =>
    cases q with
    | nil => simp [val,add]
    | cons y q =>
      simp only [add,val,Int.cast_add,ih]
      ring

theorem mul_val (a : ℤ) (p : Poly) (z : ℝ) : val (mul a p) z = a * val p z := by
  unfold mul
  induction p with
  | nil => simp [val]
  | cons x p ih =>
    simp only [List.map_cons,val,Int.cast_mul,ih]
    ring

theorem shift_eq (p : Poly) (a n : ℕ) (u z : ℝ) (hz : (n:ℝ)*z = a+u) :
    val (shift a n p) u = (n:ℝ)^p.length * val p z := by
  induction p with
  | nil => simp [val,shift]
  | cons x p ih =>
    simp only [shift,sum_val,mul_val,val,Int.cast_natCast,Int.cast_mul,Int.cast_pow,
      Int.cast_zero,mul_zero,add_zero,zero_add,List.length_cons,ih,pow_succ]
    linear_combination -(n:ℝ)^p.length * val p z * hz

theorem bound_lo (p : Poly) {u : ℝ} (hu : u ∈ Icc 0 1) : (lo p:ℝ) ≤ val p u := by
  induction p with
  | nil => simp [val,lo]
  | cons x p ih =>
    rw [lo,val,Int.cast_add,Int.cast_min,Int.cast_zero]
    apply add_le_add le_rfl
    rcases le_total 0 (val p u) with hv|hv
    · exact (min_le_left _ _).trans (mul_nonneg hu.1 hv)
    exact (min_le_right _ _).trans (ih.trans (by nlinarith [hu.2]))

variable {p : Poly} {n a j : ℕ} {l : ℤ} {z : ℝ}

theorem test_ok (h : test p l n a = true) (hn : 0 < n)
    (hz : z ∈ Icc ((a:ℝ)/n) (((a:ℝ)+1)/n)) : (l:ℝ) ≤ val p z := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [test,decide_eq_true_eq] at h
  have hu : (n:ℝ)*z-a ∈ Icc (0:ℝ) 1 := by
    constructor <;> linarith [(div_le_iff₀ hn0).mp hz.1,(le_div_iff₀ hn0).mp hz.2]
  have hl : (l:ℝ)*(n:ℝ)^p.length ≤ lo (shift a n p) := by exact_mod_cast h
  have hh := hl.trans (bound_lo _ hu)
  rw [shift_eq p a n _ z (by ring),mul_comm (l:ℝ)] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

theorem scan_ok (h : scan p l n j = true) (hn : 0 < n) (hj : 0 < j)
    (hz : z ∈ Icc 0 ((j:ℝ)/n)) : (l:ℝ) ≤ val p z := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [scan,Bool.and_eq_true] at h
    by_cases hu : (j:ℝ)/n ≤ z
    · exact test_ok h.1 hn ⟨hu,by simpa only [Nat.cast_succ] using hz.2⟩
    have hj' : 0 < j := Nat.pos_of_ne_zero (by intro he; simp [he,hz.1] at hu)
    exact ih h.2 hj' ⟨hz.1,(not_le.mp hu).le⟩

theorem diff_val (p : Poly) (z : ℝ) : ∃ v, HasDerivAt (val p) v z ∧
    ∀ i, val (degreeMul i p) z = (i:ℝ)*val p z + z*v := by
  induction p with
  | nil =>
    refine ⟨0,?_,by simp [degreeMul,val]⟩
    exact hasDerivAt_const z (0:ℝ)
  | cons x p ih =>
    obtain ⟨v,hv,he⟩ := ih
    refine ⟨_,((hasDerivAt_id' z).mul hv).const_add (x:ℝ),?_⟩
    intro i
    simp only [degreeMul,val,Int.cast_mul,Int.cast_natCast,he,Nat.cast_succ]
    ring

def P (p : Poly) (z : ℝ) := val p z / unit

theorem slope (p : Poly) (z : ℝ) : ∃ v, HasDerivAt (P p) v z ∧
    P (slopePoly p) z = P p z + z^2*v := by
  obtain ⟨v,hv,he⟩ := diff_val p z
  refine ⟨_,hv.div_const _,?_⟩
  simp only [P,slopePoly,sum_val,val,Int.cast_zero,he,Nat.cast_zero]
  ring

theorem pos_unit : (0:ℝ) < unit := by norm_num [unit]

theorem lower (h : scan p (l*tick) n j = true) (hn : 0 < n) (hj : 0 < j)
    (hz : z ∈ Icc 0 ((j:ℝ)/n)) : (l:ℝ)/10000 ≤ P p z := by
  have ha := scan_ok h hn hj hz
  rw [Int.cast_mul] at ha
  rw [P,le_div_iff₀ pos_unit]
  exact le_trans (by norm_num [unit,tick]; ring_nf; exact le_rfl) ha

theorem upper (h : scan (mul (-1) p) ((-l)*tick) n j = true) (hn : 0 < n) (hj : 0 < j)
    (hz : z ∈ Icc 0 ((j:ℝ)/n)) : P p z ≤ (l:ℝ)/10000 := by
  have ha := lower h hn hj hz
  simp only [P,mul_val,Int.cast_neg,Int.cast_one,neg_mul,one_mul,neg_div] at ha
  exact neg_le_neg_iff.mp ha

end
end VortexM2.Wall
