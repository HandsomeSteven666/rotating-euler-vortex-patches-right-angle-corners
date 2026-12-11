import VortexM2.FastBiasedElem
import Mathlib.Data.Complex.Trigonometric

/-!
# Complete Pure-3-Axiom Soundness for `BInt` Elementary Functions (`expB`, `coshB`, `cosB`, `log`)

Proves end-to-end containment soundness in `[propext, Classical.choice, Quot.sound]`:
- `encloses_expB` (via 6 halvings + degree-12 Horner + 6 squarings)
- `encloses_coshB` (via `(exp(x) + exp(x)⁻¹) / 2`)
- `encloses_cosB` (via 5 halvings + degree-16 even Horner + 5 double-angle steps)
- `encloses_logWitness` (via `expB` monotonicity check on endpoints)
- `encloses_sumFin` (finite sums over `Fin n`).
-/

namespace VortexM2
namespace BInt

/-! ### Decidable safety predicates (executed in Lean kernel GMP `Nat`) -/

def inSafeBoxB (I : BInt) : Bool :=
  decide (BBias - 2 ^ 99 ≤ I.lo) && decide (I.hi ≤ BBias + 2 ^ 99)

theorem inSafeBox_of_true {I : BInt} (h : inSafeBoxB I = true) : I.inSafeBox := by
  unfold inSafeBoxB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

def addSafeB (a b : BInt) : Bool :=
  decide (BBias ≤ a.lo + b.lo) && decide (BBias ≤ a.hi + b.hi)

theorem encloses_add_of_true {a b : BInt} {x y : ℝ}
    (ha : a.Encloses x) (hb : b.Encloses y) (hs : addSafeB a b = true) :
    (a.add b).Encloses (x + y) := by
  unfold addSafeB at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  exact encloses_add ha hb hs.1 hs.2

def subSafeB (a b : BInt) : Bool :=
  decide (b.hi ≤ a.lo + BBias) && decide (b.lo ≤ a.hi + BBias)

theorem encloses_sub_of_true {a b : BInt} {x y : ℝ}
    (ha : a.Encloses x) (hb : b.Encloses y) (hs : subSafeB a b = true) :
    (a.sub b).Encloses (x - y) := by
  unfold subSafeB at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  exact encloses_sub ha hb hs.1 hs.2

def divNatSafeB (a : BInt) (k : Nat) : Bool :=
  decide (0 < k) && decide (BBias - a.lo + (k - 1) ≤ BBias * k)

theorem encloses_divNat_of_true {a : BInt} {x : ℝ} {k : Nat}
    (ha : a.Encloses x) (hs : divNatSafeB a k = true) :
    (a.divNat k).Encloses (x / (k : ℝ)) := by
  unfold divNatSafeB at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  exact encloses_divNat ha hs.1 hs.2

def stepExpSafe (r s : BInt) (k : Nat) : Bool :=
  inSafeBoxB r && inSafeBoxB s && divNatSafeB (r.mul s) k && addSafeB one ((r.mul s).divNat k)

theorem encloses_stepExp {r s : BInt} {x y : ℝ} {k : Nat}
    (hr : r.Encloses x) (hs : s.Encloses y) (hc : stepExpSafe r s k = true) :
    (one.add ((r.mul s).divNat k)).Encloses (1 + x * y / (k : ℝ)) := by
  unfold stepExpSafe at hc
  simp only [Bool.and_eq_true] at hc
  exact encloses_add_of_true encloses_one
    (encloses_divNat_of_true (encloses_mul hr hs (inSafeBox_of_true hc.1.1.1) (inSafeBox_of_true hc.1.1.2)) hc.1.2)
    hc.2

def stepCosSafe (r2 s : BInt) (k : Nat) : Bool :=
  inSafeBoxB r2 && inSafeBoxB s && divNatSafeB (r2.mul s) k && subSafeB one ((r2.mul s).divNat k)

theorem encloses_stepCos {r2 s : BInt} {x y : ℝ} {k : Nat}
    (hr : r2.Encloses x) (hs : s.Encloses y) (hc : stepCosSafe r2 s k = true) :
    (one.sub ((r2.mul s).divNat k)).Encloses (1 - x * y / (k : ℝ)) := by
  unfold stepCosSafe at hc
  simp only [Bool.and_eq_true] at hc
  exact encloses_sub_of_true encloses_one
    (encloses_divNat_of_true (encloses_mul hr hs (inSafeBox_of_true hc.1.1.1) (inSafeBox_of_true hc.1.1.2)) hc.1.2)
    hc.2

/-! ### 1. Soundness of `expSmall12` and `expB` -/

def expSmall12Check (r : BInt) : Bool :=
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
  decide (BBias - BScale / 16 ≤ r.lo) && decide (r.hi ≤ BBias + BScale / 16) &&
  stepExpSafe r s12 12 && stepExpSafe r s11 11 && stepExpSafe r s10 10 &&
  stepExpSafe r s9 9   && stepExpSafe r s8 8   && stepExpSafe r s7 7   &&
  stepExpSafe r s6 6   && stepExpSafe r s5 5   && stepExpSafe r s4 4   &&
  stepExpSafe r s3 3   && stepExpSafe r s2 2   &&
  inSafeBoxB r && inSafeBoxB s1 && addSafeB one (r.mul s1) && decide (1 ≤ s0.lo)

theorem encloses_expSmall12 {r : BInt} {x : ℝ}
    (hr : r.Encloses x) (hc : expSmall12Check r = true) :
    (expSmall12 r).Encloses (Real.exp x) := by
  unfold expSmall12Check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo, hhi⟩, h12⟩, h11⟩, h10⟩, h9⟩, h8⟩, h7⟩, h6⟩, h5⟩, h4⟩, h3⟩, h2⟩,
    hsr⟩, hss1⟩, hadd0⟩, hs0lo⟩ := hc
  have e11 := encloses_stepExp hr encloses_one h12
  have e10 := encloses_stepExp hr e11 h11
  have e9  := encloses_stepExp hr e10 h10
  have e8  := encloses_stepExp hr e9 h9
  have e7  := encloses_stepExp hr e8 h8
  have e6  := encloses_stepExp hr e7 h7
  have e5  := encloses_stepExp hr e6 h6
  have e4  := encloses_stepExp hr e5 h5
  have e3  := encloses_stepExp hr e4 h4
  have e2  := encloses_stepExp hr e3 h3
  have e1  := encloses_stepExp hr e2 h2
  have e0  := encloses_add_of_true encloses_one
    (encloses_mul hr e1 (inSafeBox_of_true hsr) (inSafeBox_of_true hss1)) hadd0
  have h16 : (BScale / 16 : Nat) * 16 = BScale := by norm_num [BScale]
  have h16R : ((BScale / 16 : Nat) : ℝ) = (BScale : ℝ) / 16 := by
    have h : ((BScale / 16 : Nat) : ℝ) * 16 = (BScale : ℝ) := by exact_mod_cast h16
    linarith
  have hx_abs : |x| ≤ 1 / 16 := by
    rw [abs_le]
    have hloR : -(1 / 16 : ℝ) ≤ toReal r.lo := by
      unfold toReal
      rw [le_div_iff₀ BScale_pos]
      have hsub : BBias - BScale / 16 ≤ r.lo := hlo
      have hsubR : (BBias : ℝ) - ((BScale / 16 : Nat) : ℝ) ≤ (r.lo : ℝ) := by
        have hle : BScale / 16 ≤ BBias := by norm_num [BScale, BBias]
        have := Nat.cast_le (α := ℝ).mpr hsub
        rwa [Nat.cast_sub hle] at this
      linarith
    have hhiR : toReal r.hi ≤ 1 / 16 := by
      unfold toReal
      rw [div_le_iff₀ BScale_pos]
      have haddR : (r.hi : ℝ) ≤ (BBias : ℝ) + ((BScale / 16 : Nat) : ℝ) := by
        exact_mod_cast hhi
      linarith
    exact ⟨hloR.trans hr.1, hr.2.trans hhiR⟩
  have hrem := exp12_remainder_le_one_unit hx_abs
  rw [← horner_exp12_eq x] at hrem
  have hrem' : |Real.exp x - (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * (1 + x *
      (1 + x * (1 + x * (1 + x * (1 + x * (1 + x * 1 / 12) / 11) / 10) / 9) / 8) / 7) / 6) /
      5) / 4) / 3) / 2))| ≤ (1 : Nat) / (BScale : ℝ) := by
    simpa only [Nat.cast_one] using hrem
  exact encloses_widen_real e0 hrem' hs0lo

def expBCheck (x : BInt) : Bool :=
  let r := x.divNat 64
  let e0 := expSmall12 r
  let e1 := e0.sq
  let e2 := e1.sq
  let e3 := e2.sq
  let e4 := e3.sq
  let e5 := e4.sq
  divNatSafeB x 64 && expSmall12Check r &&
  inSafeBoxB e0 && inSafeBoxB e1 && inSafeBoxB e2 &&
  inSafeBoxB e3 && inSafeBoxB e4 && inSafeBoxB e5

theorem encloses_expB {x : BInt} {v : ℝ} (hx : x.Encloses v) (hc : expBCheck x = true) :
    (expB x).Encloses (Real.exp v) := by
  unfold expBCheck at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hd64, hs12⟩, hs0⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩ := hc
  have hr : (x.divNat 64).Encloses (v / 64) := by
    simpa using encloses_divNat_of_true hx hd64
  have he0 := encloses_expSmall12 hr hs12
  have he1 : (expSmall12 (x.divNat 64)).sq.Encloses (Real.exp (v / 32)) := by
    have h := encloses_mul he0 he0 (inSafeBox_of_true hs0) (inSafeBox_of_true hs0)
    rwa [← Real.exp_add, show v / 64 + v / 64 = v / 32 by ring] at h
  have he2 : (expSmall12 (x.divNat 64)).sq.sq.Encloses (Real.exp (v / 16)) := by
    have h := encloses_mul he1 he1 (inSafeBox_of_true hs1) (inSafeBox_of_true hs1)
    rwa [← Real.exp_add, show v / 32 + v / 32 = v / 16 by ring] at h
  have he3 : (expSmall12 (x.divNat 64)).sq.sq.sq.Encloses (Real.exp (v / 8)) := by
    have h := encloses_mul he2 he2 (inSafeBox_of_true hs2) (inSafeBox_of_true hs2)
    rwa [← Real.exp_add, show v / 16 + v / 16 = v / 8 by ring] at h
  have he4 : (expSmall12 (x.divNat 64)).sq.sq.sq.sq.Encloses (Real.exp (v / 4)) := by
    have h := encloses_mul he3 he3 (inSafeBox_of_true hs3) (inSafeBox_of_true hs3)
    rwa [← Real.exp_add, show v / 8 + v / 8 = v / 4 by ring] at h
  have he5 : (expSmall12 (x.divNat 64)).sq.sq.sq.sq.sq.Encloses (Real.exp (v / 2)) := by
    have h := encloses_mul he4 he4 (inSafeBox_of_true hs4) (inSafeBox_of_true hs4)
    rwa [← Real.exp_add, show v / 4 + v / 4 = v / 2 by ring] at h
  have he6 : (expB x).Encloses (Real.exp v) := by
    have h := encloses_mul he5 he5 (inSafeBox_of_true hs5) (inSafeBox_of_true hs5)
    rwa [← Real.exp_add, show v / 2 + v / 2 = v by ring] at h
  exact he6

/-! ### 2. Soundness of `coshB` and witness-checked `log` -/

def coshBCheck (x : BInt) : Bool :=
  let ex := expB x
  expBCheck x && decide (BBias < ex.lo) && addSafeB ex ex.invPos && divNatSafeB (ex.add ex.invPos) 2

theorem encloses_coshB {x : BInt} {v : ℝ} (hx : x.Encloses v) (hc : coshBCheck x = true) :
    (coshB x).Encloses (Real.cosh v) := by
  unfold coshBCheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨he, hpos⟩, hadd⟩, hdiv⟩ := hc
  have hex := encloses_expB hx he
  have hinv := encloses_invPos hex hpos
  have hsum := encloses_add_of_true hex hinv hadd
  have h2 := encloses_divNat_of_true hsum hdiv
  have hrew : (Real.exp v + (Real.exp v)⁻¹) / (2 : Nat) = Real.cosh v := by
    rw [Real.cosh_eq, Real.exp_neg]; norm_num
  rwa [hrew] at h2

def logWitnessCheck (x y : BInt) : Bool :=
  let elo := expB (mkPoint y.lo)
  let ehi := expB (mkPoint y.hi)
  decide (BBias < x.lo) && expBCheck (mkPoint y.lo) && expBCheck (mkPoint y.hi) &&
  decide (elo.hi ≤ x.lo) && decide (x.hi ≤ ehi.lo)

theorem encloses_logWitness {x y : BInt} {v : ℝ}
    (hx : x.Encloses v) (hc : logWitnessCheck x y = true) :
    y.Encloses (Real.log v) := by
  unfold logWitnessCheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hpos, helo⟩, hehi⟩, hle1⟩, hle2⟩ := hc
  have h1 : (expB (mkPoint y.lo)).Encloses (Real.exp (toReal y.lo)) :=
    encloses_expB ⟨le_rfl, le_rfl⟩ helo
  have h2 : (expB (mkPoint y.hi)).Encloses (Real.exp (toReal y.hi)) :=
    encloses_expB ⟨le_rfl, le_rfl⟩ hehi
  have hlo : Real.exp (toReal y.lo) ≤ toReal x.lo := by
    refine h1.2.trans ?_
    unfold toReal
    apply div_le_div_of_nonneg_right _ BScale_pos.le
    have : ((expB (mkPoint y.lo)).hi : ℝ) ≤ (x.lo : ℝ) := by exact_mod_cast hle1
    linarith
  have hhi : toReal x.hi ≤ Real.exp (toReal y.hi) := by
    refine le_trans ?_ h2.1
    unfold toReal
    apply div_le_div_of_nonneg_right _ BScale_pos.le
    have : (x.hi : ℝ) ≤ ((expB (mkPoint y.hi)).lo : ℝ) := by exact_mod_cast hle2
    linarith
  exact encloses_log_of_exp_check hx hpos hlo hhi

/-! ### 3. Soundness of `cosSmall16` and `cosB` -/

theorem horner_cos16_eq (r : ℝ) :
    1 - r ^ 2 * (1 - r ^ 2 * (1 - r ^ 2 * (1 - r ^ 2 * (1 - r ^ 2 * (1 - r ^ 2 *
      (1 - r ^ 2 * (1 - r ^ 2 * 1 / 240) / 182) / 132) / 90) / 56) / 30) / 12) / 2 =
    ∑ k ∈ Finset.range 17, ((Complex.I ^ k).re * r ^ k) / (Nat.factorial k : ℝ) := by
  simp [Finset.sum_range_succ, Nat.factorial, Complex.I_sq, pow_succ]
  ring

theorem cos16_remainder_le_one_unit {r : ℝ} (hr : |r| ≤ 1 / 5) :
    |Real.cos r - ∑ k ∈ Finset.range 17, ((Complex.I ^ k).re * r ^ k) / (Nat.factorial k : ℝ)| ≤
      1 / (BScale : ℝ) := by
  let z : ℂ := (r : ℂ) * Complex.I
  have hz : ‖z‖ = |r| := by simp [z, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hq : ‖z‖ / (Nat.succ 17 : ℝ) ≤ 1 / 2 := by rw [hz]; linarith
  have H := Complex.exp_bound' (x := z) (n := 17) hq
  have hre := (Complex.abs_re_le_norm (Complex.exp z - ∑ m ∈ Finset.range 17, z ^ m / (m.factorial : ℂ))).trans H
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, hz] at hre
  have hsum : (∑ m ∈ Finset.range 17, z ^ m / (m.factorial : ℂ)).re =
      ∑ m ∈ Finset.range 17, ((Complex.I ^ m).re * r ^ m) / (m.factorial : ℝ) := by
    change Complex.reAddGroupHom (∑ m ∈ Finset.range 17, z ^ m / (m.factorial : ℂ)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    change (z ^ m / (m.factorial : ℂ)).re = _
    have hm : z ^ m / (m.factorial : ℂ) = (((r ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * Complex.I ^ m) := by
      simp only [z, mul_pow]; push_cast; ring
    rw [hm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hsum] at hre
  have hpow : |r| ^ 17 ≤ (1 / 5 : ℝ) ^ 17 := pow_le_pow_left₀ (abs_nonneg r) hr 17
  have hcoef : (1 / 5 : ℝ) ^ 17 * (2 / (Nat.factorial 17 : ℝ)) ≤ 1 / (BScale : ℝ) := by
    norm_num [Nat.factorial, BScale]
  have hmul : |r| ^ 17 * (2 / (Nat.factorial 17 : ℝ)) ≤
      (1 / 5 : ℝ) ^ 17 * (2 / (Nat.factorial 17 : ℝ)) :=
    mul_le_mul_of_nonneg_right hpow (by positivity)
  have hrew : |r| ^ 17 / (Nat.factorial 17 : ℝ) * 2 = |r| ^ 17 * (2 / (Nat.factorial 17 : ℝ)) := by ring
  linarith

def cosSmall16Check (r : BInt) : Bool :=
  let r2 := r.sq
  let c8 := one
  let c7 := one.sub ((r2.mul c8).divNat 240)
  let c6 := one.sub ((r2.mul c7).divNat 182)
  let c5 := one.sub ((r2.mul c6).divNat 132)
  let c4 := one.sub ((r2.mul c5).divNat 90)
  let c3 := one.sub ((r2.mul c4).divNat 56)
  let c2 := one.sub ((r2.mul c3).divNat 30)
  let c1 := one.sub ((r2.mul c2).divNat 12)
  let c0 := one.sub ((r2.mul c1).divNat 2)
  decide (BBias - BScale / 5 ≤ r.lo) && decide (r.hi ≤ BBias + BScale / 5) &&
  inSafeBoxB r &&
  stepCosSafe r2 c8 240 && stepCosSafe r2 c7 182 && stepCosSafe r2 c6 132 &&
  stepCosSafe r2 c5 90  && stepCosSafe r2 c4 56  && stepCosSafe r2 c3 30  &&
  stepCosSafe r2 c2 12  && stepCosSafe r2 c1 2   && decide (1 ≤ c0.lo)

theorem encloses_cosSmall16 {r : BInt} {x : ℝ}
    (hr : r.Encloses x) (hc : cosSmall16Check r = true) :
    (cosSmall16 r).Encloses (Real.cos x) := by
  unfold cosSmall16Check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo, hhi⟩, hsr⟩, h8⟩, h7⟩, h6⟩, h5⟩, h4⟩, h3⟩, h2⟩, h1⟩, hc0lo⟩ := hc
  have hr2 : r.sq.Encloses (x ^ 2) := by
    rw [pow_two]; exact encloses_mul hr hr (inSafeBox_of_true hsr) (inSafeBox_of_true hsr)
  have e7 := encloses_stepCos hr2 encloses_one h8
  have e6 := encloses_stepCos hr2 e7 h7
  have e5 := encloses_stepCos hr2 e6 h6
  have e4 := encloses_stepCos hr2 e5 h5
  have e3 := encloses_stepCos hr2 e4 h4
  have e2 := encloses_stepCos hr2 e3 h3
  have e1 := encloses_stepCos hr2 e2 h2
  have e0 := encloses_stepCos hr2 e1 h1
  have h5_le : ((BScale / 5 : Nat) : ℝ) ≤ (BScale : ℝ) / 5 := by
    have h := Nat.div_mul_le_self BScale 5
    have hR : ((BScale / 5 : Nat) : ℝ) * 5 ≤ (BScale : ℝ) := by exact_mod_cast h
    linarith
  have hx_abs : |x| ≤ 1 / 5 := by
    rw [abs_le]
    have hloR : -(1 / 5 : ℝ) ≤ toReal r.lo := by
      unfold toReal
      rw [le_div_iff₀ BScale_pos]
      have hle : BScale / 5 ≤ BBias := by norm_num [BScale, BBias]
      have hsubR : (BBias : ℝ) - ((BScale / 5 : Nat) : ℝ) ≤ (r.lo : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr hlo
        rwa [Nat.cast_sub hle] at this
      linarith
    have hhiR : toReal r.hi ≤ 1 / 5 := by
      unfold toReal
      rw [div_le_iff₀ BScale_pos]
      have haddR : (r.hi : ℝ) ≤ (BBias : ℝ) + ((BScale / 5 : Nat) : ℝ) := by exact_mod_cast hhi
      linarith
    exact ⟨hloR.trans hr.1, hr.2.trans hhiR⟩
  have hrem := cos16_remainder_le_one_unit hx_abs
  rw [← horner_cos16_eq x] at hrem
  have hrem' : |Real.cos x - (1 - x ^ 2 * (1 - x ^ 2 * (1 - x ^ 2 * (1 - x ^ 2 * (1 - x ^ 2 *
      (1 - x ^ 2 * (1 - x ^ 2 * (1 - x ^ 2 * 1 / 240) / 182) / 132) / 90) / 56) / 30) /
      12) / 2)| ≤ (1 : Nat) / (BScale : ℝ) := by
    simpa only [Nat.cast_one] using hrem
  simp only [Nat.cast_ofNat] at e0
  exact encloses_widen_real e0 hrem' hc0lo

def cosDoubleCheck (c : BInt) : Bool :=
  let c2 := c.sq
  inSafeBoxB c && addSafeB c2 c2 && subSafeB (c2.add c2) one

theorem encloses_cosDouble {c : BInt} {θ : ℝ}
    (hc : c.Encloses (Real.cos θ)) (hck : cosDoubleCheck c = true) :
    (cosDouble c).Encloses (Real.cos (2 * θ)) := by
  unfold cosDoubleCheck at hck
  simp only [Bool.and_eq_true] at hck
  have h2 := encloses_mul hc hc (inSafeBox_of_true hck.1.1) (inSafeBox_of_true hck.1.1)
  have hadd := encloses_add_of_true h2 h2 hck.1.2
  have hsub := encloses_sub_of_true hadd encloses_one hck.2
  have hrew : Real.cos θ * Real.cos θ + Real.cos θ * Real.cos θ - 1 = Real.cos (2 * θ) := by
    rw [Real.cos_two_mul]; ring
  rwa [hrew] at hsub

def cosBCheck (x : BInt) : Bool :=
  let r := x.divNat 32
  let c0 := cosSmall16 r
  let c1 := cosDouble c0
  let c2 := cosDouble c1
  let c3 := cosDouble c2
  let c4 := cosDouble c3
  divNatSafeB x 32 && cosSmall16Check r &&
  cosDoubleCheck c0 && cosDoubleCheck c1 && cosDoubleCheck c2 &&
  cosDoubleCheck c3 && cosDoubleCheck c4

theorem encloses_cosB {x : BInt} {v : ℝ} (hx : x.Encloses v) (hc : cosBCheck x = true) :
    (cosB x).Encloses (Real.cos v) := by
  unfold cosBCheck at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hd32, hs16⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hc
  have hr : (x.divNat 32).Encloses (v / 32) := by simpa using encloses_divNat_of_true hx hd32
  have e0 := encloses_cosSmall16 hr hs16
  have e1 := encloses_cosDouble e0 h0
  have e2 := encloses_cosDouble e1 h1
  have e3 := encloses_cosDouble e2 h2
  have e4 := encloses_cosDouble e3 h3
  have e5 := encloses_cosDouble e4 h4
  have hrew : 2 * (2 * (2 * (2 * (2 * (v / 32))))) = v := by ring
  rwa [hrew] at e5

end BInt

#print axioms BInt.encloses_expB
#print axioms BInt.encloses_coshB
#print axioms BInt.encloses_logWitness
#print axioms BInt.encloses_cosB
end VortexM2
