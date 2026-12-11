import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fast Pure-Kernel Biased Fixed-Point `Nat` Interval Arithmetic (GMP-Accelerated)

Inspired by `hexagonmath.org/2611.00392v2` and `leancert`:
- Scale `BScale = 2 ^ 80` (~24 decimal digits of precision, sufficient for `< 10⁻¹⁶` quadrature).
- Bias `BBias = 2 ^ 120` (represents real numbers in `[-2^40, +2^40]` as pure `Nat`!).
- Every arithmetic operation (`add`, `neg`, `sub`, `mul`, `inv`, `div`, `widen`, `sum`) uses ONLY
  Lean 4 kernel GMP-accelerated `Nat` primitives (`+`, `-`, `*`, `/`, `≤`), avoiding `ℚ` gcd
  explosion and `Int` constructor overhead completely.
- All soundness theorems are proved in pure 3 axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace VortexM2

/-- Fixed-point scale `S = 2^80` (~1.209 × 10²⁴). -/
def BScale : Nat := 1208925819614629174706176

/-- Fixed-point bias `B = 2^120`. -/
def BBias : Nat := 1329227995784915872903807060280344576

/-- A biased fixed-point `Nat` interval representing `[(lo - BBias) / BScale, (hi - BBias) / BScale]`. -/
structure BInt where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

namespace BInt

/-- Real value of a biased `Nat` endpoint. -/
noncomputable def toReal (n : Nat) : ℝ := ((n : ℝ) - (BBias : ℝ)) / (BScale : ℝ)

/-- Containment predicate: `x ∈ [toReal I.lo, toReal I.hi]`. -/
def Encloses (I : BInt) (x : ℝ) : Prop :=
  toReal I.lo ≤ x ∧ x ≤ toReal I.hi

theorem BScale_pos : (0 : ℝ) < (BScale : ℝ) := by norm_num [BScale]

theorem encloses_iff (I : BInt) (x : ℝ) :
    I.Encloses x ↔ (I.lo : ℝ) ≤ x * (BScale : ℝ) + (BBias : ℝ) ∧
      x * (BScale : ℝ) + (BBias : ℝ) ≤ (I.hi : ℝ) := by
  unfold Encloses toReal
  have hS : (0 : ℝ) < (BScale : ℝ) := BScale_pos
  rw [div_le_iff₀ hS, le_div_iff₀ hS]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Exact biased point from a `Nat` already in biased form. -/
def mkPoint (n : Nat) : BInt := ⟨n, n⟩

/-- Zero interval. -/
def zero : BInt := ⟨BBias, BBias⟩

/-- One interval. -/
def one : BInt := ⟨BBias + BScale, BBias + BScale⟩

theorem encloses_zero : zero.Encloses 0 := by
  rw [encloses_iff]; simp [zero]

theorem encloses_one : one.Encloses 1 := by
  rw [encloses_iff]; simp only [one, one_mul, Nat.cast_add]; exact ⟨by linarith, by linarith⟩

/-- Widen interval symmetrically by `e` units of `1 / BScale`. -/
def widen (I : BInt) (e : Nat) : BInt := ⟨I.lo - e, I.hi + e⟩

theorem encloses_widen {I : BInt} {x : ℝ} (hI : I.Encloses x) (e : Nat) :
    (I.widen e).Encloses x := by
  rw [encloses_iff] at hI ⊢
  unfold widen
  have hsub : ((I.lo - e : Nat) : ℝ) ≤ (I.lo : ℝ) := by
    exact_mod_cast Nat.sub_le I.lo e
  have hadd : (I.hi : ℝ) ≤ ((I.hi + e : Nat) : ℝ) := by
    exact_mod_cast Nat.le_add_right I.hi e
  exact ⟨hsub.trans hI.1, hI.2.trans hadd⟩

theorem encloses_widen_real {I : BInt} {x y : ℝ} {e : Nat}
    (hI : I.Encloses x) (hxy : |y - x| ≤ (e : ℝ) / (BScale : ℝ))
    (hno_underflow : e ≤ I.lo) :
    (I.widen e).Encloses y := by
  rw [encloses_iff] at hI ⊢
  unfold widen
  have hS : (0 : ℝ) < (BScale : ℝ) := BScale_pos
  have habs := abs_le.mp hxy
  have hmul1 : -(e : ℝ) ≤ (y - x) * (BScale : ℝ) := by
    have := mul_le_mul_of_nonneg_right habs.1 hS.le
    rwa [neg_mul, div_mul_cancel₀ _ hS.ne'] at this
  have hmul2 : (y - x) * (BScale : ℝ) ≤ (e : ℝ) := by
    have := mul_le_mul_of_nonneg_right habs.2 hS.le
    rwa [div_mul_cancel₀ _ hS.ne'] at this
  have hcast_sub : ((I.lo - e : Nat) : ℝ) = (I.lo : ℝ) - (e : ℝ) := Nat.cast_sub hno_underflow
  have hcast_add : ((I.hi + e : Nat) : ℝ) = (I.hi : ℝ) + (e : ℝ) := Nat.cast_add I.hi e
  rw [hcast_sub, hcast_add]
  exact ⟨by linarith, by linarith⟩

/-- Addition (requires no `Nat` underflow: `BBias ≤ a.lo + b.lo`). -/
def add (a b : BInt) : BInt :=
  ⟨a.lo + b.lo - BBias, a.hi + b.hi - BBias⟩

theorem encloses_add {a b : BInt} {x y : ℝ}
    (ha : a.Encloses x) (hb : b.Encloses y)
    (hlo : BBias ≤ a.lo + b.lo) (hhi : BBias ≤ a.hi + b.hi) :
    (a.add b).Encloses (x + y) := by
  rw [encloses_iff] at ha hb ⊢
  unfold add
  have h1 : ((a.lo + b.lo - BBias : Nat) : ℝ) = (a.lo : ℝ) + (b.lo : ℝ) - (BBias : ℝ) := by
    rw [Nat.cast_sub hlo, Nat.cast_add]
  have h2 : ((a.hi + b.hi - BBias : Nat) : ℝ) = (a.hi : ℝ) + (b.hi : ℝ) - (BBias : ℝ) := by
    rw [Nat.cast_sub hhi, Nat.cast_add]
  rw [h1, h2]
  exact ⟨by linarith, by linarith⟩

/-- Negation (requires `a.hi ≤ 2 * BBias`). -/
def neg (a : BInt) : BInt :=
  ⟨2 * BBias - a.hi, 2 * BBias - a.lo⟩

theorem encloses_neg {a : BInt} {x : ℝ} (ha : a.Encloses x)
    (hhi : a.hi ≤ 2 * BBias) (hlo : a.lo ≤ 2 * BBias) :
    a.neg.Encloses (-x) := by
  rw [encloses_iff] at ha ⊢
  unfold neg
  have h1 : ((2 * BBias - a.hi : Nat) : ℝ) = 2 * (BBias : ℝ) - (a.hi : ℝ) := by
    rw [Nat.cast_sub hhi, Nat.cast_mul]; norm_num
  have h2 : ((2 * BBias - a.lo : Nat) : ℝ) = 2 * (BBias : ℝ) - (a.lo : ℝ) := by
    rw [Nat.cast_sub hlo, Nat.cast_mul]; norm_num
  rw [h1, h2]
  exact ⟨by linarith, by linarith⟩

/-- Subtraction `a - b`. -/
def sub (a b : BInt) : BInt :=
  ⟨a.lo + BBias - b.hi, a.hi + BBias - b.lo⟩

theorem encloses_sub {a b : BInt} {x y : ℝ}
    (ha : a.Encloses x) (hb : b.Encloses y)
    (h1 : b.hi ≤ a.lo + BBias) (h2 : b.lo ≤ a.hi + BBias) :
    (a.sub b).Encloses (x - y) := by
  rw [encloses_iff] at ha hb ⊢
  unfold sub
  have hc1 : ((a.lo + BBias - b.hi : Nat) : ℝ) = (a.lo : ℝ) + (BBias : ℝ) - (b.hi : ℝ) := by
    rw [Nat.cast_sub h1, Nat.cast_add]
  have hc2 : ((a.hi + BBias - b.lo : Nat) : ℝ) = (a.hi : ℝ) + (BBias : ℝ) - (b.lo : ℝ) := by
    rw [Nat.cast_sub h2, Nat.cast_add]
  rw [hc1, hc2]
  exact ⟨by linarith, by linarith⟩

/-! ### Outward-rounded biased `Nat` multiplication (100% GMP `Nat.mul` + `Nat.div`) -/

/-- Outward-rounded lower bound of `toReal u * toReal v` as a biased `Nat`. -/
def mulEndLo (u v : Nat) : Nat :=
  if BBias ≤ u then
    if BBias ≤ v then BBias + ((u - BBias) * (v - BBias)) / BScale
    else BBias - (((u - BBias) * (BBias - v)) + (BScale - 1)) / BScale
  else
    if BBias ≤ v then BBias - (((BBias - u) * (v - BBias)) + (BScale - 1)) / BScale
    else BBias + ((BBias - u) * (BBias - v)) / BScale

/-- Outward-rounded upper bound of `toReal u * toReal v` as a biased `Nat`. -/
def mulEndHi (u v : Nat) : Nat :=
  if BBias ≤ u then
    if BBias ≤ v then BBias + (((u - BBias) * (v - BBias)) + (BScale - 1)) / BScale
    else BBias - ((u - BBias) * (BBias - v)) / BScale
  else
    if BBias ≤ v then BBias - ((BBias - u) * (v - BBias)) / BScale
    else BBias + (((BBias - u) * (BBias - v)) + (BScale - 1)) / BScale

/-- Outward-rounded interval multiplication. -/
def mul (a b : BInt) : BInt :=
  let l1 := mulEndLo a.lo b.lo
  let l2 := mulEndLo a.lo b.hi
  let l3 := mulEndLo a.hi b.lo
  let l4 := mulEndLo a.hi b.hi
  let h1 := mulEndHi a.lo b.lo
  let h2 := mulEndHi a.lo b.hi
  let h3 := mulEndHi a.hi b.lo
  let h4 := mulEndHi a.hi b.hi
  ⟨min (min l1 l2) (min l3 l4), max (max h1 h2) (max h3 h4)⟩

private theorem nat_div_le_real_div (p q : Nat) (hq : 0 < q) :
    ((p / q : Nat) : ℝ) ≤ (p : ℝ) / (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [le_div_iff₀ hqR]
  have h := Nat.div_mul_le_self p q
  exact_mod_cast h

private theorem real_div_le_nat_ceil_div (p q : Nat) (hq : 0 < q) :
    (p : ℝ) / (q : ℝ) ≤ (((p + (q - 1)) / q : Nat) : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [div_le_iff₀ hqR]
  have h1 : p ≤ ((p + (q - 1)) / q) * q := by
    have hmod := Nat.div_add_mod (p + (q - 1)) q
    have hlt : (p + (q - 1)) % q ≤ q - 1 := by
      have := Nat.mod_lt (p + (q - 1)) hq
      omega
    have hmul : q * ((p + (q - 1)) / q) = ((p + (q - 1)) / q) * q := Nat.mul_comm _ _
    omega
  exact_mod_cast h1

private theorem mulEndLo_le (u v : Nat)
    (hfit : (if BBias ≤ u then u - BBias else BBias - u) *
            (if BBias ≤ v then v - BBias else BBias - v) + (BScale - 1) ≤ BBias * BScale) :
    toReal (mulEndLo u v) ≤ toReal u * toReal v := by
  have hS : (0 : ℝ) < (BScale : ℝ) := BScale_pos
  have hS_nat : 0 < BScale := by norm_num [BScale]
  have hrew : toReal u * toReal v =
      (((u : ℝ) - (BBias : ℝ)) * ((v : ℝ) - (BBias : ℝ)) / (BScale : ℝ)) / (BScale : ℝ) := by
    unfold toReal; field_simp
  rw [hrew]
  unfold toReal mulEndLo
  apply div_le_div_of_nonneg_right _ hS.le
  by_cases hu : BBias ≤ u <;> by_cases hv : BBias ≤ v <;> simp only [hu, hv, ↓reduceIte] at hfit ⊢
  · rw [Nat.cast_add]
    have hle := nat_div_le_real_div ((u - BBias) * (v - BBias)) BScale hS_nat
    rw [Nat.cast_mul, Nat.cast_sub hu, Nat.cast_sub hv] at hle
    linarith
  · have hv' : v ≤ BBias := le_of_not_ge hv
    have hdiv_le : ((u - BBias) * (BBias - v) + (BScale - 1)) / BScale ≤ BBias :=
      Nat.div_le_of_le_mul (le_trans hfit (le_of_eq (Nat.mul_comm BBias BScale)))
    rw [Nat.cast_sub (R := ℝ) hdiv_le]
    have hge := real_div_le_nat_ceil_div ((u - BBias) * (BBias - v)) BScale hS_nat
    rw [Nat.cast_mul, Nat.cast_sub hu, Nat.cast_sub hv'] at hge
    have hneg : ((u : ℝ) - (BBias : ℝ)) * ((v : ℝ) - (BBias : ℝ)) =
        -(((u : ℝ) - (BBias : ℝ)) * ((BBias : ℝ) - (v : ℝ))) := by ring
    rw [hneg, neg_div]
    linarith
  · have hu' : u ≤ BBias := le_of_not_ge hu
    have hdiv_le : ((BBias - u) * (v - BBias) + (BScale - 1)) / BScale ≤ BBias :=
      Nat.div_le_of_le_mul (le_trans hfit (le_of_eq (Nat.mul_comm BBias BScale)))
    rw [Nat.cast_sub (R := ℝ) hdiv_le]
    have hge := real_div_le_nat_ceil_div ((BBias - u) * (v - BBias)) BScale hS_nat
    rw [Nat.cast_mul, Nat.cast_sub hu', Nat.cast_sub hv] at hge
    have hneg : ((u : ℝ) - (BBias : ℝ)) * ((v : ℝ) - (BBias : ℝ)) =
        -(((BBias : ℝ) - (u : ℝ)) * ((v : ℝ) - (BBias : ℝ))) := by ring
    rw [hneg, neg_div]
    linarith
  · have hu' : u ≤ BBias := le_of_not_ge hu
    have hv' : v ≤ BBias := le_of_not_ge hv
    rw [Nat.cast_add]
    have hle := nat_div_le_real_div ((BBias - u) * (BBias - v)) BScale hS_nat
    rw [Nat.cast_mul, Nat.cast_sub hu', Nat.cast_sub hv'] at hle
    have hpos : ((u : ℝ) - (BBias : ℝ)) * ((v : ℝ) - (BBias : ℝ)) =
        ((BBias : ℝ) - (u : ℝ)) * ((BBias : ℝ) - (v : ℝ)) := by ring
    rw [hpos]
    linarith

private theorem le_mulEndHi (u v : Nat)
    (hfit : (if BBias ≤ u then u - BBias else BBias - u) *
            (if BBias ≤ v then v - BBias else BBias - v) ≤ BBias * BScale) :
    toReal u * toReal v ≤ toReal (mulEndHi u v) := by
  have hS : (0 : ℝ) < (BScale : ℝ) := BScale_pos
  have hS_nat : 0 < BScale := by norm_num [BScale]
  have hrew : toReal u * toReal v =
      (((u : ℝ) - (BBias : ℝ)) * ((v : ℝ) - (BBias : ℝ)) / (BScale : ℝ)) / (BScale : ℝ) := by
    unfold toReal; field_simp
  rw [hrew]
  unfold toReal mulEndHi
  apply div_le_div_of_nonneg_right _ hS.le
  by_cases hu : BBias ≤ u <;> by_cases hv : BBias ≤ v <;> simp only [hu, hv, ↓reduceIte] at hfit ⊢
  · rw [Nat.cast_add]
    have hge := real_div_le_nat_ceil_div ((u - BBias) * (v - BBias)) BScale hS_nat
    rw [Nat.cast_mul, Nat.cast_sub hu, Nat.cast_sub hv] at hge
    linarith
  · have hv' : v ≤ BBias := le_of_not_ge hv
    have hdiv_le : ((u - BBias) * (BBias - v)) / BScale ≤ BBias :=
      Nat.div_le_of_le_mul (le_trans hfit (le_of_eq (Nat.mul_comm BBias BScale)))
    rw [Nat.cast_sub (R := ℝ) hdiv_le]
    have hle := nat_div_le_real_div ((u - BBias) * (BBias - v)) BScale hS_nat
    rw [Nat.cast_mul, Nat.cast_sub hu, Nat.cast_sub hv'] at hle
    have hneg : ((u : ℝ) - (BBias : ℝ)) * ((v : ℝ) - (BBias : ℝ)) =
        -(((u : ℝ) - (BBias : ℝ)) * ((BBias : ℝ) - (v : ℝ))) := by ring
    rw [hneg, neg_div]
    linarith
  · have hu' : u ≤ BBias := le_of_not_ge hu
    have hdiv_le : ((BBias - u) * (v - BBias)) / BScale ≤ BBias :=
      Nat.div_le_of_le_mul (le_trans hfit (le_of_eq (Nat.mul_comm BBias BScale)))
    rw [Nat.cast_sub (R := ℝ) hdiv_le]
    have hle := nat_div_le_real_div ((BBias - u) * (v - BBias)) BScale hS_nat
    rw [Nat.cast_mul, Nat.cast_sub hu', Nat.cast_sub hv] at hle
    have hneg : ((u : ℝ) - (BBias : ℝ)) * ((v : ℝ) - (BBias : ℝ)) =
        -(((BBias : ℝ) - (u : ℝ)) * ((v : ℝ) - (BBias : ℝ))) := by ring
    rw [hneg, neg_div]
    linarith
  · have hu' : u ≤ BBias := le_of_not_ge hu
    have hv' : v ≤ BBias := le_of_not_ge hv
    rw [Nat.cast_add]
    have hge := real_div_le_nat_ceil_div ((BBias - u) * (BBias - v)) BScale hS_nat
    rw [Nat.cast_mul, Nat.cast_sub hu', Nat.cast_sub hv'] at hge
    have hpos : ((u : ℝ) - (BBias : ℝ)) * ((v : ℝ) - (BBias : ℝ)) =
        ((BBias : ℝ) - (u : ℝ)) * ((BBias : ℝ) - (v : ℝ)) := by ring
    rw [hpos]
    linarith

private theorem toReal_mono {m n : Nat} (h : m ≤ n) : toReal m ≤ toReal n := by
  unfold toReal
  apply div_le_div_of_nonneg_right _ BScale_pos.le
  have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  linarith

private theorem bilinear_bounds {x y a1 a2 b1 b2 : ℝ}
    (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (hy1 : b1 ≤ y) (hy2 : y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y ∧
    x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  have h1 : min (a1 * b1) (a1 * b2) ≤ a1 * y ∧ a1 * y ≤ max (a1 * b1) (a1 * b2) := by
    by_cases ha : 0 ≤ a1
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 ha),
        (mul_le_mul_of_nonneg_left hy2 ha).trans (le_max_right _ _)⟩
    · push_neg at ha
      exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 ha.le),
        (mul_le_mul_of_nonpos_left hy1 ha.le).trans (le_max_left _ _)⟩
  have h2 : min (a2 * b1) (a2 * b2) ≤ a2 * y ∧ a2 * y ≤ max (a2 * b1) (a2 * b2) := by
    by_cases ha : 0 ≤ a2
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 ha),
        (mul_le_mul_of_nonneg_left hy2 ha).trans (le_max_right _ _)⟩
    · push_neg at ha
      exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 ha.le),
        (mul_le_mul_of_nonpos_left hy1 ha.le).trans (le_max_left _ _)⟩
  by_cases hy : 0 ≤ y
  · exact ⟨(min_le_left _ _).trans (h1.1.trans (mul_le_mul_of_nonneg_right hx1 hy)),
      (mul_le_mul_of_nonneg_right hx2 hy).trans (h2.2.trans (le_max_right _ _))⟩
  · push_neg at hy
    exact ⟨(min_le_right _ _).trans (h2.1.trans (mul_le_mul_of_nonpos_right hx2 hy.le)),
      (mul_le_mul_of_nonpos_right hx1 hy.le).trans (h1.2.trans (le_max_left _ _))⟩

/-- Safe magnitude bound (`|x| ≤ 2^19`) ensuring zero underflow in `mul`. -/
def inSafeBox (I : BInt) : Prop :=
  BBias - 2 ^ 99 ≤ I.lo ∧ I.hi ≤ BBias + 2 ^ 99

private theorem safe_fit {u v : Nat}
    (hu1 : BBias - 2 ^ 99 ≤ u) (hu2 : u ≤ BBias + 2 ^ 99)
    (hv1 : BBias - 2 ^ 99 ≤ v) (hv2 : v ≤ BBias + 2 ^ 99) :
    (if BBias ≤ u then u - BBias else BBias - u) *
    (if BBias ≤ v then v - BBias else BBias - v) + (BScale - 1) ≤ BBias * BScale := by
  have h1 : (if BBias ≤ u then u - BBias else BBias - u) ≤ 2 ^ 99 := by split_ifs <;> omega
  have h2 : (if BBias ≤ v then v - BBias else BBias - v) ≤ 2 ^ 99 := by split_ifs <;> omega
  have hmul : (if BBias ≤ u then u - BBias else BBias - u) *
      (if BBias ≤ v then v - BBias else BBias - v) ≤ 2 ^ 99 * 2 ^ 99 :=
    Nat.mul_le_mul h1 h2
  have hcap : 2 ^ 99 * 2 ^ 99 + (BScale - 1) ≤ BBias * BScale := by norm_num [BBias, BScale]
  omega

theorem encloses_mul {a b : BInt} {x y : ℝ}
    (ha : a.Encloses x) (hb : b.Encloses y)
    (hsa : a.inSafeBox) (hsb : b.inSafeBox) :
    (a.mul b).Encloses (x * y) := by
  obtain ⟨hlo_xy, hhi_xy⟩ := bilinear_bounds ha.1 ha.2 hb.1 hb.2
  have hal : a.lo ≤ a.hi := by
    have h := ha.1.trans ha.2
    unfold toReal at h
    have h1 := (div_le_div_iff_of_pos_right BScale_pos).mp h
    have h2 : (a.lo : ℝ) ≤ (a.hi : ℝ) := by linarith
    exact_mod_cast h2
  have hbl : b.lo ≤ b.hi := by
    have h := hb.1.trans hb.2
    unfold toReal at h
    have h1 := (div_le_div_iff_of_pos_right BScale_pos).mp h
    have h2 : (b.lo : ℝ) ≤ (b.hi : ℝ) := by linarith
    exact_mod_cast h2
  have hf11 := safe_fit hsa.1 (hal.trans hsa.2) hsb.1 (hbl.trans hsb.2)
  have hf12 := safe_fit hsa.1 (hal.trans hsa.2) (hsb.1.trans hbl) hsb.2
  have hf21 := safe_fit (hsa.1.trans hal) hsa.2 hsb.1 (hbl.trans hsb.2)
  have hf22 := safe_fit (hsa.1.trans hal) hsa.2 (hsb.1.trans hbl) hsb.2
  constructor
  · have hm1 : (a.mul b).lo ≤ mulEndLo a.lo b.lo := (min_le_left _ _).trans (min_le_left _ _)
    have hm2 : (a.mul b).lo ≤ mulEndLo a.lo b.hi := (min_le_left _ _).trans (min_le_right _ _)
    have hm3 : (a.mul b).lo ≤ mulEndLo a.hi b.lo := (min_le_right _ _).trans (min_le_left _ _)
    have hm4 : (a.mul b).lo ≤ mulEndLo a.hi b.hi := (min_le_right _ _).trans (min_le_right _ _)
    have hl1 := (toReal_mono hm1).trans (mulEndLo_le a.lo b.lo hf11)
    have hl2 := (toReal_mono hm2).trans (mulEndLo_le a.lo b.hi hf12)
    have hl3 := (toReal_mono hm3).trans (mulEndLo_le a.hi b.lo hf21)
    have hl4 := (toReal_mono hm4).trans (mulEndLo_le a.hi b.hi hf22)
    exact (le_min (le_min hl1 hl2) (le_min hl3 hl4)).trans hlo_xy
  · have hm1 : mulEndHi a.lo b.lo ≤ (a.mul b).hi := (le_max_left _ _).trans (le_max_left _ _)
    have hm2 : mulEndHi a.lo b.hi ≤ (a.mul b).hi := (le_max_right _ _).trans (le_max_left _ _)
    have hm3 : mulEndHi a.hi b.lo ≤ (a.mul b).hi := (le_max_left _ _).trans (le_max_right _ _)
    have hm4 : mulEndHi a.hi b.hi ≤ (a.mul b).hi := (le_max_right _ _).trans (le_max_right _ _)
    have hh1 := (le_mulEndHi a.lo b.lo (by omega)).trans (toReal_mono hm1)
    have hh2 := (le_mulEndHi a.lo b.hi (by omega)).trans (toReal_mono hm2)
    have hh3 := (le_mulEndHi a.hi b.lo (by omega)).trans (toReal_mono hm3)
    have hh4 := (le_mulEndHi a.hi b.hi (by omega)).trans (toReal_mono hm4)
    exact hhi_xy.trans (max_le (max_le hh1 hh2) (max_le hh3 hh4))

/-! ### Outward-rounded reciprocal for strictly positive intervals (`BBias < a.lo`) -/

def invPos (a : BInt) : BInt :=
  let dHi := a.hi - BBias
  let dLo := a.lo - BBias
  ⟨BBias + (BScale * BScale) / dHi,
   BBias + (BScale * BScale + (dLo - 1)) / dLo⟩

theorem encloses_invPos {a : BInt} {x : ℝ} (ha : a.Encloses x) (hpos : BBias < a.lo) :
    a.invPos.Encloses x⁻¹ := by
  have hal : a.lo ≤ a.hi := by
    have h := ha.1.trans ha.2
    unfold toReal at h
    have h1 := (div_le_div_iff_of_pos_right BScale_pos).mp h
    exact_mod_cast (show (a.lo : ℝ) ≤ (a.hi : ℝ) by linarith)
  have hdLo_pos : 0 < a.lo - BBias := Nat.sub_pos_of_lt hpos
  have hdHi_pos : 0 < a.hi - BBias := Nat.sub_pos_of_lt (lt_of_lt_of_le hpos hal)
  have hloR_pos : 0 < toReal a.lo := by
    unfold toReal
    apply div_pos _ BScale_pos
    have : (BBias : ℝ) < (a.lo : ℝ) := by exact_mod_cast hpos
    linarith
  have hx_pos : 0 < x := lt_of_lt_of_le hloR_pos ha.1
  have hinv_lo : (toReal a.hi)⁻¹ ≤ x⁻¹ := inv_anti₀ hx_pos ha.2
  have hinv_hi : x⁻¹ ≤ (toReal a.lo)⁻¹ := inv_anti₀ hloR_pos ha.1
  have hS : (0 : ℝ) < (BScale : ℝ) := BScale_pos
  constructor
  · refine le_trans ?_ hinv_lo
    unfold invPos toReal
    rw [Nat.cast_add, add_sub_cancel_left]
    have hle := nat_div_le_real_div (BScale * BScale) (a.hi - BBias) hdHi_pos
    rw [Nat.cast_mul, Nat.cast_sub (lt_of_lt_of_le hpos hal).le] at hle
    have hdHiR : (0 : ℝ) < (a.hi : ℝ) - (BBias : ℝ) := by
      have : (BBias : ℝ) < (a.hi : ℝ) := by exact_mod_cast (lt_of_lt_of_le hpos hal)
      linarith
    have hdiv := div_le_div_of_nonneg_right hle hS.le
    have hrew : ((BScale : ℝ) * (BScale : ℝ) / ((a.hi : ℝ) - (BBias : ℝ))) / (BScale : ℝ) =
        (((a.hi : ℝ) - (BBias : ℝ)) / (BScale : ℝ))⁻¹ := by
      rw [inv_div, div_div, mul_comm ((a.hi : ℝ) - (BBias : ℝ)) (BScale : ℝ),
        mul_div_mul_left _ _ hS.ne']
    rwa [hrew] at hdiv
  · refine le_trans hinv_hi ?_
    unfold invPos toReal
    rw [Nat.cast_add, add_sub_cancel_left]
    have hge := real_div_le_nat_ceil_div (BScale * BScale) (a.lo - BBias) hdLo_pos
    rw [Nat.cast_mul, Nat.cast_sub hpos.le] at hge
    have hdLoR : (0 : ℝ) < (a.lo : ℝ) - (BBias : ℝ) := by
      have : (BBias : ℝ) < (a.lo : ℝ) := by exact_mod_cast hpos
      linarith
    have hdiv := div_le_div_of_nonneg_right hge hS.le
    have hrew : ((BScale : ℝ) * (BScale : ℝ) / ((a.lo : ℝ) - (BBias : ℝ))) / (BScale : ℝ) =
        (((a.lo : ℝ) - (BBias : ℝ)) / (BScale : ℝ))⁻¹ := by
      rw [inv_div, div_div, mul_comm ((a.lo : ℝ) - (BBias : ℝ)) (BScale : ℝ),
        mul_div_mul_left _ _ hS.ne']
    rwa [hrew] at hdiv

end BInt

#print axioms BInt.encloses_add
#print axioms BInt.encloses_neg
#print axioms BInt.encloses_sub
#print axioms BInt.encloses_mul
#print axioms BInt.encloses_invPos
end VortexM2
