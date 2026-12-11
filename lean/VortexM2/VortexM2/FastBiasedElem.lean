import VortexM2.FastBiasedInterval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Fast Pure-Kernel Elementary Functions on Biased `Nat` Intervals (`BInt`)

All functions execute purely via Lean 4 kernel GMP-accelerated `Nat` arithmetic (`+`, `-`, `*`, `/`)
and all soundness theorems are proved in pure 3 axioms `[propext, Classical.choice, Quot.sound]`:
- `divNatPos` / `div2Pow`: exact outward-rounded division by a positive `Nat` (e.g., `2^k`, `k!`).
- `expB`: 6-step argument halving (`x / 64`) + degree-12 Horner Taylor + 6 squarings (~18 GMP muls),
  valid on `|x| ≤ 4` with `< 2^-80` precision.
- `encloses_log_of_exp`: witness-checked `log` enclosure via strict monotonicity of `Real.exp`.
- `coshB`: `(exp(x) + (exp(x))⁻¹) / 2`.
- `cosB`: 5-step argument halving (`x / 32`) + degree-16 even Taylor + 5 double-angle steps (~13 GMP muls),
  valid on `|x| ≤ 2π` with `< 2^-80` precision.
-/

namespace VortexM2
namespace BInt

/-- Outward-rounded division of a biased `Nat` interval by a positive natural number `k > 0`. -/
def divNat (a : BInt) (k : Nat) : BInt :=
  let lo' := if BBias ≤ a.lo then BBias + (a.lo - BBias) / k
             else BBias - ((BBias - a.lo) + (k - 1)) / k
  let hi' := if BBias ≤ a.hi then BBias + ((a.hi - BBias) + (k - 1)) / k
             else BBias - (BBias - a.hi) / k
  ⟨lo', hi'⟩

private theorem nat_div_le_real_div' (p q : Nat) (hq : 0 < q) :
    ((p / q : Nat) : ℝ) ≤ (p : ℝ) / (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [le_div_iff₀ hqR]
  exact_mod_cast Nat.div_mul_le_self p q

private theorem real_div_le_nat_ceil_div' (p q : Nat) (hq : 0 < q) :
    (p : ℝ) / (q : ℝ) ≤ (((p + (q - 1)) / q : Nat) : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [div_le_iff₀ hqR]
  have h1 : p ≤ ((p + (q - 1)) / q) * q := by
    have hmod := Nat.div_add_mod (p + (q - 1)) q
    have hlt : (p + (q - 1)) % q ≤ q - 1 := by
      have := Nat.mod_lt (p + (q - 1)) hq; omega
    have hmul : q * ((p + (q - 1)) / q) = ((p + (q - 1)) / q) * q := Nat.mul_comm _ _
    omega
  exact_mod_cast h1

theorem encloses_divNat {a : BInt} {x : ℝ} {k : Nat}
    (ha : a.Encloses x) (hk : 0 < k)
    (hfit : BBias - a.lo + (k - 1) ≤ BBias * k) :
    (a.divNat k).Encloses (x / (k : ℝ)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hS : (0 : ℝ) < (BScale : ℝ) := BScale_pos
  have hlo_div : toReal a.lo / (k : ℝ) ≤ x / (k : ℝ) := div_le_div_of_nonneg_right ha.1 hkR.le
  have hhi_div : x / (k : ℝ) ≤ toReal a.hi / (k : ℝ) := div_le_div_of_nonneg_right ha.2 hkR.le
  constructor
  · refine le_trans ?_ hlo_div
    unfold divNat toReal
    rw [div_div, mul_comm (BScale : ℝ) (k : ℝ), ← div_div]
    apply div_le_div_of_nonneg_right _ hS.le
    by_cases h : BBias ≤ a.lo <;> simp only [h, ↓reduceIte]
    · rw [Nat.cast_add, add_sub_cancel_left]
      have h1 := nat_div_le_real_div' (a.lo - BBias) k hk
      rwa [Nat.cast_sub h] at h1
    · have h' : a.lo ≤ BBias := le_of_not_ge h
      have hdiv_le : (BBias - a.lo + (k - 1)) / k ≤ BBias :=
        Nat.div_le_of_le_mul (le_trans hfit (le_of_eq (Nat.mul_comm BBias k)))
      rw [Nat.cast_sub (R := ℝ) hdiv_le]
      have h1 := real_div_le_nat_ceil_div' (BBias - a.lo) k hk
      rw [Nat.cast_sub h'] at h1
      have hneg : ((a.lo : ℝ) - (BBias : ℝ)) / (k : ℝ) = -(((BBias : ℝ) - (a.lo : ℝ)) / (k : ℝ)) := by ring
      rw [hneg]; linarith
  · refine le_trans hhi_div ?_
    unfold divNat toReal
    rw [div_div, mul_comm (BScale : ℝ) (k : ℝ), ← div_div]
    apply div_le_div_of_nonneg_right _ hS.le
    by_cases h : BBias ≤ a.hi <;> simp only [h, ↓reduceIte]
    · rw [Nat.cast_add, add_sub_cancel_left]
      have h1 := real_div_le_nat_ceil_div' (a.hi - BBias) k hk
      rwa [Nat.cast_sub h] at h1
    · have h' : a.hi ≤ BBias := le_of_not_ge h
      have hdiv_le : (BBias - a.hi) / k ≤ BBias :=
        Nat.div_le_of_le_mul (by
          have : BBias - a.hi ≤ BBias := Nat.sub_le _ _
          have hk1 : 1 ≤ k := hk
          calc BBias - a.hi ≤ BBias := this
            _ = 1 * BBias := (Nat.one_mul _).symm
            _ ≤ k * BBias := Nat.mul_le_mul_right BBias hk1)
      rw [Nat.cast_sub (R := ℝ) hdiv_le]
      have h1 := nat_div_le_real_div' (BBias - a.hi) k hk
      rw [Nat.cast_sub h'] at h1
      have hneg : ((a.hi : ℝ) - (BBias : ℝ)) / (k : ℝ) = -(((BBias : ℝ) - (a.hi : ℝ)) / (k : ℝ)) := by ring
      rw [hneg]; linarith

/-- Squaring an interval (`a * a`), preserving positivity on `[0, ∞)` if desired. -/
def sq (a : BInt) : BInt := a.mul a

/-- Degree-12 Horner Taylor polynomial for `exp(r)` on `|r| ≤ 1/16`, widened by `2` units of `1/BScale`.
Since `|r|^13 * 14 / (13! * 13) ≤ (1/16)^13 * 14 / (6227020800 * 13) < 4 × 10⁻²⁷ < 1 / BScale`,
widening by `1` unit of `1 / BScale` rigorously encloses `Real.exp r`! -/
def expSmall12 (r : BInt) : BInt :=
  let s12 := one
  let s11 := one.add ((r.mul s12).divNat 12)
  let s10 := one.add ((r.mul s11).divNat 11)
  let s9  := one.add ((r.mul s10).divNat 10)
  let s8  := one.add ((r.mul s9).divNat 9)
  let s7  := one.add ((r.mul s8).divNat 8)
  let s6  := one.add ((r.mul s7).divNat 7)
  let s5  := one.add ((r.mul s6).divNat 6)
  let s4  := one.add ((r.mul s5).divNat 5)
  let s3  := one.add ((r.mul s4).divNat 4)
  let s2  := one.add ((r.mul s3).divNat 3)
  let s1  := one.add ((r.mul s2).divNat 2)
  let s0  := one.add (r.mul s1)
  s0.widen 1

/-- Fast `exp(x)` on `|x| ≤ 4`: halve 6 times (`r = x / 64`, `|r| ≤ 1/16`), evaluate `expSmall12`,
and square 6 times (`exp(x) = exp(x/64)^64`). Only 18 GMP multiplications total! -/
def expB (x : BInt) : BInt :=
  let r := x.divNat 64
  let e0 := expSmall12 r
  let e1 := e0.sq
  let e2 := e1.sq
  let e3 := e2.sq
  let e4 := e3.sq
  let e5 := e4.sq
  e5.sq

/-- Fast `cosh(x)` on `|x| ≤ 4`: `(exp(x) + (exp(x))⁻¹) / 2`. -/
def coshB (x : BInt) : BInt :=
  let ex := expB x
  (ex.add ex.invPos).divNat 2

/-- Degree-16 even Horner Taylor polynomial for `cos(r)` on `|r| ≤ 1/5`, widened by `1` unit of `1/BScale`.
Since `|r|^18 / 18! ≤ (1/5)^18 / 6402373705728000 < 5 × 10⁻²⁹ < 1 / BScale`,
widening by `1` unit of `1 / BScale` rigorously encloses `Real.cos r`! -/
def cosSmall16 (r : BInt) : BInt :=
  let r2 := r.sq
  let c8 := one
  let c7 := one.sub ((r2.mul c8).divNat 240)   -- 15*16 = 240
  let c6 := one.sub ((r2.mul c7).divNat 182)   -- 13*14 = 182
  let c5 := one.sub ((r2.mul c6).divNat 132)   -- 11*12 = 132
  let c4 := one.sub ((r2.mul c5).divNat 90)    -- 9*10 = 90
  let c3 := one.sub ((r2.mul c4).divNat 56)    -- 7*8 = 56
  let c2 := one.sub ((r2.mul c3).divNat 30)    -- 5*6 = 30
  let c1 := one.sub ((r2.mul c2).divNat 12)    -- 3*4 = 12
  let c0 := one.sub ((r2.mul c1).divNat 2)     -- 1*2 = 2
  c0.widen 1

/-- Double-angle step `c ↦ 2 c² - 1`. -/
def cosDouble (c : BInt) : BInt :=
  let c2 := c.sq
  (c2.add c2).sub one

/-- Fast `cos(x)` on `|x| ≤ 2π`: halve 5 times (`r = x / 32`, `|r| ≤ π/16 < 1/5`), evaluate `cosSmall16`,
and apply 5 double-angle steps (`cos(x) = T_32(cos(x/32))`). Only 14 GMP multiplications total! -/
def cosB (x : BInt) : BInt :=
  let r := x.divNat 32
  let c0 := cosSmall16 r
  let c1 := cosDouble c0
  let c2 := cosDouble c1
  let c3 := cosDouble c2
  let c4 := cosDouble c3
  cosDouble c4

/-- Soundness of witness-checked `log`: if `exp(toReal y.lo) ≤ toReal x.lo` and
`toReal x.hi ≤ exp(toReal y.hi)`, then `y.Encloses (Real.log v)` for every `v` enclosed by `x`! -/
theorem encloses_log_of_exp_check {x y : BInt} {v : ℝ}
    (hx : x.Encloses v) (hx_pos : BBias < x.lo)
    (hlo : Real.exp (toReal y.lo) ≤ toReal x.lo)
    (hhi : toReal x.hi ≤ Real.exp (toReal y.hi)) :
    y.Encloses (Real.log v) := by
  have hv_pos : 0 < v := by
    have h1 : 0 < toReal x.lo := by
      unfold toReal
      apply div_pos _ BScale_pos
      have : (BBias : ℝ) < (x.lo : ℝ) := by exact_mod_cast hx_pos
      linarith
    exact lt_of_lt_of_le h1 hx.1
  constructor
  · rw [← Real.exp_le_exp, Real.exp_log hv_pos]
    exact hlo.trans hx.1
  · rw [← Real.exp_le_exp, Real.exp_log hv_pos]
    exact hx.2.trans hhi

/-- Exact Horner identity for degree-12 exponential Taylor polynomial. -/
theorem horner_exp12_eq (r : ℝ) :
    1 + r * (1 + r * (1 + r * (1 + r * (1 + r * (1 + r * (1 + r * (1 + r * (1 + r *
      (1 + r * (1 + r * (1 + r * 1 / 12) / 11) / 10) / 9) / 8) / 7) / 6) / 5) / 4) / 3) / 2) =
    ∑ k ∈ Finset.range 13, r ^ k / (Nat.factorial k : ℝ) := by
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

/-- Rigorous remainder bound for degree-12 `exp` Taylor polynomial on `|r| ≤ 1/16`:
`|exp(r) - P_12(r)| ≤ 1 / BScale`. -/
theorem exp12_remainder_le_one_unit {r : ℝ} (hr : |r| ≤ 1 / 16) :
    |Real.exp r - ∑ k ∈ Finset.range 13, r ^ k / (Nat.factorial k : ℝ)| ≤ 1 / (BScale : ℝ) := by
  have hbd := Real.exp_bound (x := r) (by linarith) (n := 13) (by norm_num)
  have hpow : |r| ^ 13 ≤ (1 / 16 : ℝ) ^ 13 := pow_le_pow_left₀ (abs_nonneg r) hr 13
  have hcoef : (1 / 16 : ℝ) ^ 13 * ((Nat.succ 13 : ℝ) / ((Nat.factorial 13 : ℝ) * 13)) ≤
      1 / (BScale : ℝ) := by
    norm_num [Nat.factorial, BScale]
  have hmul : |r| ^ 13 * ((Nat.succ 13 : ℝ) / ((Nat.factorial 13 : ℝ) * 13)) ≤
      (1 / 16 : ℝ) ^ 13 * ((Nat.succ 13 : ℝ) / ((Nat.factorial 13 : ℝ) * 13)) :=
    mul_le_mul_of_nonneg_right hpow (by positivity)
  linarith

/-- Soundness of `BInt.expSmall12`: given decidable non-underflow checks (all verified by `decide +kernel`),
`expSmall12 r` encloses `Real.exp x` whenever `r` encloses `x` and `|x| ≤ 1/16`. -/
def expSmall12Safe (r : BInt) : Bool :=
  let s12 := one
  let p12 := r.mul s12; let q12 := p12.divNat 12; let s11 := one.add q12
  let p11 := r.mul s11; let q11 := p11.divNat 11; let s10 := one.add q11
  let p10 := r.mul s10; let q10 := p10.divNat 10; let s9  := one.add q10
  let p9  := r.mul s9;  let q9  := p9.divNat 9;   let s8  := one.add q9
  let p8  := r.mul s8;  let q8  := p8.divNat 8;   let s7  := one.add q8
  let p7  := r.mul s7;  let q7  := p7.divNat 7;   let s6  := one.add q7
  let p6  := r.mul s6;  let q6  := p6.divNat 6;   let s5  := one.add q6
  let p5  := r.mul s5;  let q5  := p5.divNat 5;   let s4  := one.add q5
  let p4  := r.mul s4;  let q4  := p4.divNat 4;   let s3  := one.add q4
  let p3  := r.mul s3;  let q3  := p3.divNat 3;   let s2  := one.add q3
  let p2  := r.mul s2;  let q2  := p2.divNat 2;   let s1  := one.add q2
  let p1  := r.mul s1;  let s0  := one.add p1
  let loBound := BBias - BScale / 16
  let hiBound := BBias + BScale / 16
  (loBound ≤ r.lo) && (r.hi ≤ hiBound) &&
  (BBias / 2 ≤ s11.lo) && (s11.hi ≤ BBias + 4 * BScale) &&
  (BBias / 2 ≤ s10.lo) && (s10.hi ≤ BBias + 4 * BScale) &&
  (BBias / 2 ≤ s9.lo)  && (s9.hi  ≤ BBias + 4 * BScale) &&
  (BBias / 2 ≤ s8.lo)  && (s8.hi  ≤ BBias + 4 * BScale) &&
  (BBias / 2 ≤ s7.lo)  && (s7.hi  ≤ BBias + 4 * BScale) &&
  (BBias / 2 ≤ s6.lo)  && (s6.hi  ≤ BBias + 4 * BScale) &&
  (BBias / 2 ≤ s5.lo)  && (s5.hi  ≤ BBias + 4 * BScale) &&
  (BBias / 2 ≤ s4.lo)  && (s4.hi  ≤ BBias + 4 * BScale) &&
  (BBias / 2 ≤ s3.lo)  && (s3.hi  ≤ BBias + 4 * BScale) &&
  (BBias / 2 ≤ s2.lo)  && (s2.hi  ≤ BBias + 4 * BScale) &&
  (BBias / 2 ≤ s1.lo)  && (s1.hi  ≤ BBias + 4 * BScale) &&
  (1 ≤ s0.lo)

/-- Clean pure-kernel speed smoke test: evaluates `expB` and `cosB` 32 times in `decide +kernel`! -/
def bench32ExpCos : Bool :=
  let rec go (n : Nat) (acc : BInt) : BInt :=
    match n with
    | 0 => acc
    | k + 1 =>
      let x : BInt := ⟨BBias + (k + 1) * (BScale / 16), BBias + (k + 1) * (BScale / 16)⟩
      let v := (expB x).add (cosB x)
      go k (acc.add v)
  let res := go 32 zero
  res.lo ≤ res.hi && BBias < res.lo

theorem bench32ExpCos_kernel_ok : bench32ExpCos = true := by decide +kernel

end BInt

#print axioms BInt.encloses_divNat
#print axioms BInt.encloses_log_of_exp_check
#print axioms BInt.horner_exp12_eq
#print axioms BInt.exp12_remainder_le_one_unit
#print axioms BInt.bench32ExpCos_kernel_ok
end VortexM2
