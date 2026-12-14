import VortexM2.FastBiasedSound

/-!
# Fast Range-Only Soundness for `expB`, `coshB`, `cosB`, and `logWitnessCheckFast`

Eliminates the exponential call-by-name re-evaluation overhead of `expBCheck`, `coshBCheck`,
and `cosBCheck` by proving once and for all that:
- `|x| ≤ 4` implies `expBCheck x = true` and `coshBCheck x = true`
- `|x| ≤ 63/10` (`> 2π`) implies `cosBCheck x = true`
- `expB4` (4 halvings for `|y| ≤ 1`) accelerates `logWitnessCheckFast` with zero `expBCheck` overhead.
-/

namespace VortexM2
namespace BInt

private theorem lo_le_hi_of_encloses {a : BInt} {x : ℝ} (ha : a.Encloses x) : a.lo ≤ a.hi := by
  have h1 : toReal a.lo ≤ toReal a.hi := ha.1.trans ha.2
  unfold toReal at h1
  rw [div_le_div_iff_of_pos_right BScale_pos] at h1
  exact_mod_cast (by linarith : (a.lo : ℝ) ≤ (a.hi : ℝ))

private theorem mul_le_endpoints {a b : BInt} : (a.mul b).lo ≤ (a.mul b).hi := by
  have hle : ∀ u v : ℕ, mulEndLo u v ≤ mulEndHi u v := by
    intro u v
    unfold mulEndLo mulEndHi
    split_ifs
    · apply Nat.add_le_add_left
      exact Nat.div_le_div_right (Nat.le_add_right _ _)
    · exact Nat.sub_le_sub_left (Nat.div_le_div_right (Nat.le_add_right _ _)) BBias
    · exact Nat.sub_le_sub_left (Nat.div_le_div_right (Nat.le_add_right _ _)) BBias
    · apply Nat.add_le_add_left
      exact Nat.div_le_div_right (Nat.le_add_right _ _)
  unfold BInt.mul; dsimp only
  exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
    (le_trans (hle a.lo b.lo) (le_trans (le_max_left _ _) (le_max_left _ _))))

private theorem divNat_le_endpoints {a : BInt} {k : ℕ} (ha : a.lo ≤ a.hi) :
    (a.divNat k).lo ≤ (a.divNat k).hi := by
  unfold divNat; dsimp only
  split_ifs with h1 h2 h2
  · have hsub : a.lo - BBias ≤ a.hi - BBias := Nat.sub_le_sub_right ha BBias
    have hdiv := Nat.div_le_div_right (c := k) (le_trans hsub (Nat.le_add_right (a.hi - BBias) (k - 1)))
    omega
  · omega
  · exact le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
  · have hsub : BBias - a.hi ≤ BBias - a.lo := Nat.sub_le_sub_left ha BBias
    have hdiv := Nat.div_le_div_right (c := k) (le_trans hsub (Nat.le_add_right (BBias - a.lo) (k - 1)))
    exact Nat.sub_le_sub_left hdiv BBias

private theorem mulEnd_sym_bound {u v M N K : ℕ}
    (hu1 : BBias - M ≤ u) (hu2 : u ≤ BBias + M)
    (hv1 : BBias - N ≤ v) (hv2 : v ≤ BBias + N)
    (hK : (M * N + (BScale - 1)) / BScale ≤ K) :
    BBias - K ≤ mulEndLo u v ∧ mulEndHi u v ≤ BBias + K := by
  have hdu : (if BBias ≤ u then u - BBias else BBias - u) ≤ M := by split_ifs <;> omega
  have hdv : (if BBias ≤ v then v - BBias else BBias - v) ≤ N := by split_ifs <;> omega
  have hprod : (if BBias ≤ u then u - BBias else BBias - u) *
      (if BBias ≤ v then v - BBias else BBias - v) ≤ M * N := Nat.mul_le_mul hdu hdv
  have hdiv1 : ((if BBias ≤ u then u - BBias else BBias - u) *
      (if BBias ≤ v then v - BBias else BBias - v)) / BScale ≤ K :=
    le_trans (Nat.div_le_div_right (le_trans hprod (Nat.le_add_right _ _))) hK
  have hdiv2 : ((if BBias ≤ u then u - BBias else BBias - u) *
      (if BBias ≤ v then v - BBias else BBias - v) + (BScale - 1)) / BScale ≤ K :=
    le_trans (Nat.div_le_div_right (Nat.add_le_add_right hprod _)) hK
  constructor
  · unfold mulEndLo
    split_ifs with h1 h2 h2
    · exact le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
    · have : (u - BBias) * (BBias - v) + (BScale - 1) ≤ M * N + (BScale - 1) :=
        Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _
      have hd := le_trans (Nat.div_le_div_right (c := BScale) this) hK
      exact Nat.sub_le_sub_left hd BBias
    · have : (BBias - u) * (v - BBias) + (BScale - 1) ≤ M * N + (BScale - 1) :=
        Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _
      have hd := le_trans (Nat.div_le_div_right (c := BScale) this) hK
      exact Nat.sub_le_sub_left hd BBias
    · exact le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
  · unfold mulEndHi
    split_ifs with h1 h2 h2
    · have : (u - BBias) * (v - BBias) + (BScale - 1) ≤ M * N + (BScale - 1) :=
        Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _
      have hd := le_trans (Nat.div_le_div_right (c := BScale) this) hK
      exact Nat.add_le_add_left hd BBias
    · exact le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
    · exact le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
    · have : (BBias - u) * (BBias - v) + (BScale - 1) ≤ M * N + (BScale - 1) :=
        Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _
      have hd := le_trans (Nat.div_le_div_right (c := BScale) this) hK
      exact Nat.add_le_add_left hd BBias

private theorem mul_sym_bound {a b : BInt} {M N K : ℕ}
    (hale : a.lo ≤ a.hi) (hble : b.lo ≤ b.hi)
    (ha1 : BBias - M ≤ a.lo) (ha2 : a.hi ≤ BBias + M)
    (hb1 : BBias - N ≤ b.lo) (hb2 : b.hi ≤ BBias + N)
    (hM99 : M ≤ 2 ^ 99) (hN99 : N ≤ 2 ^ 99)
    (hK : (M * N + (BScale - 1)) / BScale ≤ K) :
    a.inSafeBox ∧ b.inSafeBox ∧
    BBias - K ≤ (a.mul b).lo ∧ (a.mul b).hi ≤ BBias + K := by
  have hSa : a.inSafeBox := ⟨le_trans (Nat.sub_le_sub_left hM99 BBias) ha1, le_trans ha2 (Nat.add_le_add_left hM99 BBias)⟩
  have hSb : b.inSafeBox := ⟨le_trans (Nat.sub_le_sub_left hN99 BBias) hb1, le_trans hb2 (Nat.add_le_add_left hN99 BBias)⟩
  have h1 := mulEnd_sym_bound ha1 (le_trans hale ha2) hb1 (le_trans hble hb2) hK
  have h2 := mulEnd_sym_bound ha1 (le_trans hale ha2) (le_trans hb1 hble) hb2 hK
  have h3 := mulEnd_sym_bound (le_trans ha1 hale) ha2 hb1 (le_trans hble hb2) hK
  have h4 := mulEnd_sym_bound (le_trans ha1 hale) ha2 (le_trans hb1 hble) hb2 hK
  refine ⟨hSa, hSb, ?_, ?_⟩
  · unfold BInt.mul; dsimp only
    exact le_min (le_min h1.1 h2.1) (le_min h3.1 h4.1)
  · unfold BInt.mul; dsimp only
    exact max_le (max_le h1.2 h2.2) (max_le h3.2 h4.2)

private theorem divNat_range_step {a : BInt} {M k : ℕ} (hk : 0 < k)
    (ha1 : BBias - M ≤ a.lo) (ha2 : a.hi ≤ BBias + M) (hMB : M + k ≤ BBias * k) :
    divNatSafeB a k = true ∧
    BBias - (M + k - 1) / k ≤ (a.divNat k).lo ∧
    (a.divNat k).hi ≤ BBias + (M + k - 1) / k := by
  have hsafe : divNatSafeB a k = true := by
    unfold divNatSafeB; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hk, by omega⟩
  refine ⟨hsafe, ?_, ?_⟩
  · unfold divNat; dsimp only
    split_ifs with h
    · exact le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
    · have : BBias - a.lo + (k - 1) ≤ M + k - 1 := by omega
      have hdiv := Nat.div_le_div_right (c := k) this
      exact Nat.sub_le_sub_left hdiv BBias
  · unfold divNat; dsimp only
    split_ifs with h
    · have : a.hi - BBias + (k - 1) ≤ M + k - 1 := by omega
      have hdiv := Nat.div_le_div_right (c := k) this
      exact Nat.add_le_add_left hdiv BBias
    · exact le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)

private theorem sq_pos_bound {e : BInt} {lo hi : ℕ}
    (hle : e.lo ≤ e.hi)
    (h1 : BBias + lo ≤ e.lo) (h2 : e.hi ≤ BBias + hi) (hhi99 : hi ≤ 2 ^ 99) :
    e.inSafeBox ∧
    BBias + (lo * lo) / BScale ≤ e.sq.lo ∧
    e.sq.hi ≤ BBias + (hi * hi + BScale - 1) / BScale := by
  have hS : e.inSafeBox := ⟨by omega, by omega⟩
  refine ⟨hS, ?_, ?_⟩
  · have hC : ∀ u v, BBias + lo ≤ u → BBias + lo ≤ v → BBias + (lo * lo) / BScale ≤ mulEndLo u v := by
      intro u v hu hv
      unfold mulEndLo
      have hu' : BBias ≤ u := by omega
      have hv' : BBias ≤ v := by omega
      simp only [hu', hv', ↓reduceIte]
      have hmul : lo * lo ≤ (u - BBias) * (v - BBias) := Nat.mul_le_mul (by omega) (by omega)
      have hdiv := Nat.div_le_div_right (c := BScale) hmul
      omega
    unfold BInt.sq BInt.mul; dsimp only
    exact le_min (le_min (hC e.lo e.lo h1 h1) (hC e.lo e.hi h1 (by omega)))
      (le_min (hC e.hi e.lo (by omega) h1) (hC e.hi e.hi (by omega) (by omega)))
  · have hC : ∀ u v, BBias ≤ u → u ≤ BBias + hi → BBias ≤ v → v ≤ BBias + hi →
        mulEndHi u v ≤ BBias + (hi * hi + BScale - 1) / BScale := by
      intro u v hu0 hu1 hv0 hv1
      unfold mulEndHi
      simp only [hu0, hv0, ↓reduceIte]
      have hmul : (u - BBias) * (v - BBias) ≤ hi * hi := Nat.mul_le_mul (by omega) (by omega)
      have hS1 : 1 ≤ BScale := by norm_num [BScale]
      have hdiv := Nat.div_le_div_right (c := BScale) (by omega : (u - BBias) * (v - BBias) + (BScale - 1) ≤ hi * hi + BScale - 1)
      exact Nat.add_le_add_left hdiv BBias
    unfold BInt.sq BInt.mul; dsimp only
    exact max_le (max_le (hC e.lo e.lo (by omega) (by omega) (by omega) (by omega))
      (hC e.lo e.hi (by omega) (by omega) (by omega) h2))
      (max_le (hC e.hi e.lo (by omega) h2 (by omega) (by omega))
      (hC e.hi e.hi (by omega) h2 (by omega) h2))

/-! ### Fast Range-Only `expB`, `coshB`, `expB4`, and `logWitnessCheckFast` -/

def expRangeOk (x : BInt) : Bool :=
  decide (BBias - 4 * BScale ≤ x.lo) && decide (x.hi ≤ BBias + 4 * BScale)

def expSmallRangeOk (x : BInt) : Bool :=
  decide (BBias - BScale ≤ x.lo) && decide (x.hi ≤ BBias + BScale)

/-- 4-halving `expB4` for `|x| ≤ 1`: 12-term Horner + 4 squarings. -/
def expB4 (x : BInt) : BInt :=
  let r := x.divNat 16
  let e0 := expSmall12 r
  let e1 := e0.sq
  let e2 := e1.sq
  let e3 := e2.sq
  e3.sq

private theorem expSmall12_auto {r : BInt} (hle : r.lo ≤ r.hi)
    (hr1 : BBias - BScale / 16 ≤ r.lo) (hr2 : r.hi ≤ BBias + BScale / 16) :
    expSmall12Check r = true ∧
    BBias + 7 * (BScale / 8) ≤ (expSmall12 r).lo ∧
    (expSmall12 r).hi ≤ BBias + 9 * (BScale / 8) := by
  have hstep : ∀ (s : BInt) (k : ℕ), 2 ≤ k → k ≤ 12 →
      s.lo ≤ s.hi →
      BBias - 2 * BScale ≤ s.lo → s.hi ≤ BBias + 2 * BScale →
      stepExpSafe r s k = true ∧
      (one.add ((r.mul s).divNat k)).lo ≤ (one.add ((r.mul s).divNat k)).hi ∧
      BBias + BScale - BScale / 8 ≤ (one.add ((r.mul s).divNat k)).lo ∧
      (one.add ((r.mul s).divNat k)).hi ≤ BBias + BScale + BScale / 8 := by
    intro s k hk hk12 hsle hs1 hs2
    have hmul := mul_sym_bound hle hsle hr1 hr2 hs1 hs2
      (by norm_num [BScale]) (by norm_num [BScale])
      (K := 3 * (BScale / 16)) (by norm_num [BScale])
    have hdiv := divNat_range_step (a := r.mul s) (M := 3 * (BScale / 16)) (k := k)
      (by omega) hmul.2.2.1 hmul.2.2.2 (by
        have h1 : 3 * (BScale / 16) + 12 ≤ BBias := by norm_num [BScale, BBias]
        have h2 : BBias * 2 ≤ BBias * k := Nat.mul_le_mul_left BBias hk
        omega)
    have hdiv_le : (3 * (BScale / 16) + k - 1) / k ≤ BScale / 8 := by
      apply Nat.div_le_of_le_mul
      have h1 : 2 * (BScale / 8) ≤ k * (BScale / 8) := Nat.mul_le_mul_right _ hk
      have h2 : 3 * (BScale / 16) + 12 ≤ 2 * (BScale / 8) := by norm_num [BScale]
      omega
    have hd1 := le_trans (Nat.sub_le_sub_left hdiv_le BBias) hdiv.2.1
    have hd2 := le_trans hdiv.2.2 (Nat.add_le_add_left hdiv_le BBias)
    have hdle := divNat_le_endpoints (a := r.mul s) (k := k) mul_le_endpoints
    have haddSafe : addSafeB one ((r.mul s).divNat k) = true := by
      unfold addSafeB one; dsimp only; simp only [Bool.and_eq_true, decide_eq_true_eq]
      have : BScale / 8 ≤ BScale := by norm_num [BScale]
      omega
    have hsafe : stepExpSafe r s k = true := by
      unfold stepExpSafe inSafeBoxB
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨hmul.1.1, hmul.1.2⟩, ⟨hmul.2.1.1, hmul.2.1.2⟩⟩, hdiv.1⟩, haddSafe⟩
    refine ⟨hsafe, ?_, ?_, ?_⟩ <;> (unfold BInt.add one; dsimp only; omega)
  have h12_2 : ∀ s : BInt,
      BBias + BScale - BScale / 8 ≤ s.lo → s.hi ≤ BBias + BScale + BScale / 8 →
      BBias - 2 * BScale ≤ s.lo ∧ s.hi ≤ BBias + 2 * BScale := by
    intro s h1 h2
    have hbd : BScale + BScale / 8 ≤ 2 * BScale := by norm_num [BScale]
    omega
  set s12 := one
  have h12_init : s12.lo ≤ s12.hi ∧ BBias - 2 * BScale ≤ s12.lo ∧ s12.hi ≤ BBias + 2 * BScale := by
    unfold s12 one; dsimp only; norm_num [BScale, BBias]
  obtain ⟨hs12, hl11, ha11, hb11⟩ := hstep s12 12 (by norm_num) (by norm_num) h12_init.1 h12_init.2.1 h12_init.2.2
  set s11 := one.add ((r.mul s12).divNat 12)
  obtain ⟨hs11, hl10, ha10, hb10⟩ := hstep s11 11 (by norm_num) (by norm_num) hl11 (h12_2 _ ha11 hb11).1 (h12_2 _ ha11 hb11).2
  set s10 := one.add ((r.mul s11).divNat 11)
  obtain ⟨hs10, hl9, ha9, hb9⟩ := hstep s10 10 (by norm_num) (by norm_num) hl10 (h12_2 _ ha10 hb10).1 (h12_2 _ ha10 hb10).2
  set s9 := one.add ((r.mul s10).divNat 10)
  obtain ⟨hs9, hl8, ha8, hb8⟩ := hstep s9 9 (by norm_num) (by norm_num) hl9 (h12_2 _ ha9 hb9).1 (h12_2 _ ha9 hb9).2
  set s8 := one.add ((r.mul s9).divNat 9)
  obtain ⟨hs8, hl7, ha7, hb7⟩ := hstep s8 8 (by norm_num) (by norm_num) hl8 (h12_2 _ ha8 hb8).1 (h12_2 _ ha8 hb8).2
  set s7 := one.add ((r.mul s8).divNat 8)
  obtain ⟨hs7, hl6, ha6, hb6⟩ := hstep s7 7 (by norm_num) (by norm_num) hl7 (h12_2 _ ha7 hb7).1 (h12_2 _ ha7 hb7).2
  set s6 := one.add ((r.mul s7).divNat 7)
  obtain ⟨hs6, hl5, ha5, hb5⟩ := hstep s6 6 (by norm_num) (by norm_num) hl6 (h12_2 _ ha6 hb6).1 (h12_2 _ ha6 hb6).2
  set s5 := one.add ((r.mul s6).divNat 6)
  obtain ⟨hs5, hl4, ha4, hb4⟩ := hstep s5 5 (by norm_num) (by norm_num) hl5 (h12_2 _ ha5 hb5).1 (h12_2 _ ha5 hb5).2
  set s4 := one.add ((r.mul s5).divNat 5)
  obtain ⟨hs4, hl3, ha3, hb3⟩ := hstep s4 4 (by norm_num) (by norm_num) hl4 (h12_2 _ ha4 hb4).1 (h12_2 _ ha4 hb4).2
  set s3 := one.add ((r.mul s4).divNat 4)
  obtain ⟨hs3, hl2, ha2, hb2⟩ := hstep s3 3 (by norm_num) (by norm_num) hl3 (h12_2 _ ha3 hb3).1 (h12_2 _ ha3 hb3).2
  set s2 := one.add ((r.mul s3).divNat 3)
  obtain ⟨hs2, hl1, ha1, hb1⟩ := hstep s2 2 (by norm_num) (by norm_num) hl2 (h12_2 _ ha2 hb2).1 (h12_2 _ ha2 hb2).2
  set s1 := one.add ((r.mul s2).divNat 2)
  have hs1_sym : BBias - 9 * (BScale / 8) ≤ s1.lo ∧ s1.hi ≤ BBias + 9 * (BScale / 8) := by
    have h1 : BBias - 9 * (BScale / 8) ≤ BBias + BScale - BScale / 8 := by norm_num [BScale, BBias]
    have h2 : BBias + BScale + BScale / 8 = BBias + 9 * (BScale / 8) := by norm_num [BScale, BBias]
    exact ⟨le_trans h1 ha1, le_trans hb1 (le_of_eq h2)⟩
  have hmul0 := mul_sym_bound hle hl1 hr1 hr2 hs1_sym.1 hs1_sym.2
    (by norm_num [BScale]) (by norm_num [BScale])
    (K := BScale / 8 - 1) (by norm_num [BScale])
  have hadd0 : addSafeB one (r.mul s1) = true := by
    unfold addSafeB one; dsimp only; simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hbd : BScale / 8 ≤ BScale := by norm_num [BScale]
    omega
  set s0 := one.add (r.mul s1)
  have hs0_bd : BBias + BScale - (BScale / 8 - 1) ≤ s0.lo ∧ s0.hi ≤ BBias + BScale + (BScale / 8 - 1) := by
    unfold s0 BInt.add one; dsimp only; omega
  have h78 : BScale - BScale / 8 = 7 * (BScale / 8) := by norm_num [BScale]
  have h98 : BScale + BScale / 8 = 9 * (BScale / 8) := by norm_num [BScale]
  refine ⟨?_, ?_, ?_⟩
  · unfold expSmall12Check inSafeBoxB
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr1, hr2⟩, hs12⟩, hs11⟩, hs10⟩, hs9⟩, hs8⟩, hs7⟩, hs6⟩, hs5⟩, hs4⟩, hs3⟩, hs2⟩,
      ⟨hmul0.1.1, hmul0.1.2⟩⟩, ⟨hmul0.2.1.1, hmul0.2.1.2⟩⟩, hadd0⟩, ?_⟩
    have : 1 ≤ BBias + 7 * (BScale / 8) := by norm_num [BScale, BBias]
    change 1 ≤ s0.lo; omega
  · change BBias + 7 * (BScale / 8) ≤ (s0.widen 1).lo
    have h1 : 1 ≤ BScale / 8 := by norm_num [BScale]
    have h2 : BScale / 8 ≤ BScale := by norm_num [BScale]
    unfold widen; dsimp only; omega
  · change (s0.widen 1).hi ≤ BBias + 9 * (BScale / 8)
    have h1 : 1 ≤ BScale / 8 := by norm_num [BScale]
    unfold widen; dsimp only; omega

theorem encloses_expB_of_range {x : BInt} {v : ℝ}
    (hx : x.Encloses v) (hr : expRangeOk x = true) :
    (expB x).Encloses (Real.exp v) ∧ BBias < (expB x).lo := by
  unfold expRangeOk at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  have hxle := lo_le_hi_of_encloses hx
  have hd64 := divNat_range_step (a := x) (M := 4 * BScale) (k := 64) (by norm_num) hr.1 hr.2
    (by norm_num [BScale, BBias])
  have hr_bd : BBias - BScale / 16 ≤ (x.divNat 64).lo ∧ (x.divNat 64).hi ≤ BBias + BScale / 16 := by
    have h1 : (4 * BScale + 64 - 1) / 64 = BScale / 16 := by norm_num [BScale]
    exact ⟨by rw [← h1]; exact hd64.2.1, by rw [← h1]; exact hd64.2.2⟩
  obtain ⟨h12ok, he0_lo, he0_hi⟩ := expSmall12_auto (divNat_le_endpoints hxle) hr_bd.1 hr_bd.2
  set e0 := expSmall12 (x.divNat 64)
  have he0_le := lo_le_hi_of_encloses (encloses_expSmall12 (encloses_divNat_of_true hx hd64.1) h12ok)
  obtain ⟨hs0, he1_lo, he1_hi⟩ := sq_pos_bound he0_le he0_lo he0_hi (by norm_num [BScale])
  have hlo1 : BBias + 3 * (BScale / 4) ≤ e0.sq.lo := le_trans (by norm_num [BScale, BBias]) he1_lo
  have hhi1 : e0.sq.hi ≤ BBias + 13 * (BScale / 10) := le_trans he1_hi (by norm_num [BScale, BBias])
  obtain ⟨hs1, he2_lo, he2_hi⟩ := sq_pos_bound mul_le_endpoints hlo1 hhi1 (by norm_num [BScale])
  have hlo2 : BBias + BScale / 2 ≤ e0.sq.sq.lo := le_trans (by norm_num [BScale, BBias]) he2_lo
  have hhi2 : e0.sq.sq.hi ≤ BBias + 17 * (BScale / 10) := le_trans he2_hi (by norm_num [BScale, BBias])
  obtain ⟨hs2, he3_lo, he3_hi⟩ := sq_pos_bound mul_le_endpoints hlo2 hhi2 (by norm_num [BScale])
  have hlo3 : BBias + BScale / 4 ≤ e0.sq.sq.sq.lo := le_trans (by norm_num [BScale, BBias]) he3_lo
  have hhi3 : e0.sq.sq.sq.hi ≤ BBias + 3 * BScale := le_trans he3_hi (by norm_num [BScale, BBias])
  obtain ⟨hs3, he4_lo, he4_hi⟩ := sq_pos_bound mul_le_endpoints hlo3 hhi3 (by norm_num [BScale])
  have hlo4 : BBias + BScale / 16 ≤ e0.sq.sq.sq.sq.lo := le_trans (by norm_num [BScale, BBias]) he4_lo
  have hhi4 : e0.sq.sq.sq.sq.hi ≤ BBias + 10 * BScale := le_trans he4_hi (by norm_num [BScale, BBias])
  obtain ⟨hs4, he5_lo, he5_hi⟩ := sq_pos_bound mul_le_endpoints hlo4 hhi4 (by norm_num [BScale])
  have hlo5 : BBias + BScale / 256 ≤ e0.sq.sq.sq.sq.sq.lo := le_trans (by norm_num [BScale, BBias]) he5_lo
  have hhi5 : e0.sq.sq.sq.sq.sq.hi ≤ BBias + 100 * BScale := le_trans he5_hi (by norm_num [BScale, BBias])
  obtain ⟨hs5, he6_lo, _⟩ := sq_pos_bound mul_le_endpoints hlo5 hhi5 (by norm_num [BScale])
  have hchk : expBCheck x = true := by
    unfold expBCheck inSafeBoxB
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨hd64.1, h12ok⟩, ⟨hs0.1, hs0.2⟩⟩, ⟨hs1.1, hs1.2⟩⟩, ⟨hs2.1, hs2.2⟩⟩,
      ⟨hs3.1, hs3.2⟩⟩, ⟨hs4.1, hs4.2⟩⟩, ⟨hs5.1, hs5.2⟩⟩
  refine ⟨encloses_expB hx hchk, ?_⟩
  have hpos : 0 < (BScale / 256) * (BScale / 256) / BScale := by norm_num [BScale]
  change BBias < e0.sq.sq.sq.sq.sq.sq.lo
  exact lt_of_lt_of_le (by omega) he6_lo

theorem encloses_coshB_of_range {x : BInt} {v : ℝ}
    (hx : x.Encloses v) (hr : expRangeOk x = true) :
    (coshB x).Encloses (Real.cosh v) := by
  obtain ⟨hex, hpos⟩ := encloses_expB_of_range hx hr
  have hinv := encloses_invPos hex hpos
  have hex_le := lo_le_hi_of_encloses hex
  have hinv_lo : BBias ≤ (expB x).invPos.lo := by unfold BInt.invPos; dsimp; exact Nat.le_add_right _ _
  have hinv_hi : BBias ≤ (expB x).invPos.hi := by unfold BInt.invPos; dsimp; exact Nat.le_add_right _ _
  have hadd : addSafeB (expB x) (expB x).invPos = true := by
    unfold addSafeB; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hdiv : divNatSafeB ((expB x).add (expB x).invPos) 2 = true := by
    unfold divNatSafeB BInt.add; dsimp only; simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hlo : BBias ≤ (expB x).lo + (expB x).invPos.lo - BBias := by omega
    have h1 : 1 ≤ BBias * 2 := by norm_num [BBias]
    exact ⟨by norm_num, by omega⟩
  have hsum := encloses_add_of_true hex hinv hadd
  have h2 := encloses_divNat_of_true hsum hdiv
  have hrew : (Real.exp v + (Real.exp v)⁻¹) / (2 : Nat) = Real.cosh v := by
    rw [Real.cosh_eq, Real.exp_neg]; norm_num
  rwa [hrew] at h2

theorem encloses_expB4_of_range {x : BInt} {v : ℝ}
    (hx : x.Encloses v) (hr : expSmallRangeOk x = true) :
    (expB4 x).Encloses (Real.exp v) := by
  unfold expSmallRangeOk at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  have hxle := lo_le_hi_of_encloses hx
  have hd16 := divNat_range_step (a := x) (M := BScale) (k := 16) (by norm_num) hr.1 hr.2
    (by norm_num [BScale, BBias])
  have hr_bd : BBias - BScale / 16 ≤ (x.divNat 16).lo ∧ (x.divNat 16).hi ≤ BBias + BScale / 16 := by
    have h1 : (BScale + 16 - 1) / 16 = BScale / 16 := by norm_num [BScale]
    exact ⟨by rw [← h1]; exact hd16.2.1, by rw [← h1]; exact hd16.2.2⟩
  obtain ⟨h12ok, he0_lo, he0_hi⟩ := expSmall12_auto (divNat_le_endpoints hxle) hr_bd.1 hr_bd.2
  have hr_enc : (x.divNat 16).Encloses (v / 16) := by simpa using encloses_divNat_of_true hx hd16.1
  have he0_enc := encloses_expSmall12 hr_enc h12ok
  set e0 := expSmall12 (x.divNat 16)
  have he0_le := lo_le_hi_of_encloses he0_enc
  obtain ⟨hs0, he1_lo, he1_hi⟩ := sq_pos_bound he0_le he0_lo he0_hi (by norm_num [BScale])
  have hlo1 : BBias + 3 * (BScale / 4) ≤ e0.sq.lo := le_trans (by norm_num [BScale, BBias]) he1_lo
  have hhi1 : e0.sq.hi ≤ BBias + 13 * (BScale / 10) := le_trans he1_hi (by norm_num [BScale, BBias])
  obtain ⟨hs1, he2_lo, he2_hi⟩ := sq_pos_bound mul_le_endpoints hlo1 hhi1 (by norm_num [BScale])
  have hlo2 : BBias + BScale / 2 ≤ e0.sq.sq.lo := le_trans (by norm_num [BScale, BBias]) he2_lo
  have hhi2 : e0.sq.sq.hi ≤ BBias + 17 * (BScale / 10) := le_trans he2_hi (by norm_num [BScale, BBias])
  obtain ⟨hs2, he3_lo, he3_hi⟩ := sq_pos_bound mul_le_endpoints hlo2 hhi2 (by norm_num [BScale])
  have hlo3 : BBias + BScale / 4 ≤ e0.sq.sq.sq.lo := le_trans (by norm_num [BScale, BBias]) he3_lo
  have hhi3 : e0.sq.sq.sq.hi ≤ BBias + 3 * BScale := le_trans he3_hi (by norm_num [BScale, BBias])
  obtain ⟨hs3, _, _⟩ := sq_pos_bound mul_le_endpoints hlo3 hhi3 (by norm_num [BScale])
  have he1 : e0.sq.Encloses (Real.exp (v / 8)) := by
    have h := encloses_mul he0_enc he0_enc hs0 hs0
    rwa [← Real.exp_add, show v / 16 + v / 16 = v / 8 by ring] at h
  have he2 : e0.sq.sq.Encloses (Real.exp (v / 4)) := by
    have h := encloses_mul he1 he1 hs1 hs1
    rwa [← Real.exp_add, show v / 8 + v / 8 = v / 4 by ring] at h
  have he3 : e0.sq.sq.sq.Encloses (Real.exp (v / 2)) := by
    have h := encloses_mul he2 he2 hs2 hs2
    rwa [← Real.exp_add, show v / 4 + v / 4 = v / 2 by ring] at h
  have he4 : e0.sq.sq.sq.sq.Encloses (Real.exp v) := by
    have h := encloses_mul he3 he3 hs3 hs3
    rwa [← Real.exp_add, show v / 2 + v / 2 = v by ring] at h
  exact he4

/-- Fast witness-checked logarithm on `|y| ≤ 1`: uses `expB4` (4 squarings, zero `expBCheck`!). -/
def logWitnessCheckFast (x y : BInt) : Bool :=
  let elo := expB4 (mkPoint y.lo)
  let ehi := expB4 (mkPoint y.hi)
  decide (BBias < x.lo) &&
  expSmallRangeOk (mkPoint y.lo) && expSmallRangeOk (mkPoint y.hi) &&
  decide (elo.hi ≤ x.lo) && decide (x.hi ≤ ehi.lo)

theorem encloses_logWitnessFast {x y : BInt} {v : ℝ}
    (hx : x.Encloses v) (hc : logWitnessCheckFast x y = true) :
    y.Encloses (Real.log v) := by
  unfold logWitnessCheckFast at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hpos, helo⟩, hehi⟩, hle1⟩, hle2⟩ := hc
  have h1 : (expB4 (mkPoint y.lo)).Encloses (Real.exp (toReal y.lo)) :=
    encloses_expB4_of_range ⟨le_rfl, le_rfl⟩ helo
  have h2 : (expB4 (mkPoint y.hi)).Encloses (Real.exp (toReal y.hi)) :=
    encloses_expB4_of_range ⟨le_rfl, le_rfl⟩ hehi
  have hlo : Real.exp (toReal y.lo) ≤ toReal x.lo := by
    refine h1.2.trans ?_
    unfold toReal
    apply div_le_div_of_nonneg_right _ BScale_pos.le
    have : ((expB4 (mkPoint y.lo)).hi : ℝ) ≤ (x.lo : ℝ) := by exact_mod_cast hle1
    linarith
  have hhi : toReal x.hi ≤ Real.exp (toReal y.hi) := by
    refine le_trans ?_ h2.1
    unfold toReal
    apply div_le_div_of_nonneg_right _ BScale_pos.le
    have : (x.hi : ℝ) ≤ ((expB4 (mkPoint y.hi)).lo : ℝ) := by exact_mod_cast hle2
    linarith
  exact encloses_log_of_exp_check hx hpos hlo hhi

/-! ### Fast Range-Only `cosB` (`|x| ≤ 63/10`) -/

def cosRangeOk (x : BInt) : Bool :=
  decide (BBias - 63 * (BScale / 10) ≤ x.lo) && decide (x.hi ≤ BBias + 63 * (BScale / 10))

private theorem cosDouble_pos_step {c : BInt} {a b : ℕ}
    (hcle : c.lo ≤ c.hi) (ha : BBias + a ≤ c.lo) (hb : c.hi ≤ BBias + b) (hb3 : b ≤ 3 * BScale) :
    cosDoubleCheck c = true ∧
    (cosDouble c).lo ≤ (cosDouble c).hi ∧
    BBias + 2 * ((a * a) / BScale) - BScale ≤ (cosDouble c).lo ∧
    (cosDouble c).hi ≤ BBias + 2 * ((b * b + BScale - 1) / BScale) - BScale := by
  have h3_99 : 3 * BScale ≤ 2 ^ 99 := by norm_num [BScale]
  obtain ⟨hs, hsq_lo, hsq_hi⟩ := sq_pos_bound hcle ha hb (le_trans hb3 h3_99)
  have hsq_le : c.sq.lo ≤ c.sq.hi := mul_le_endpoints
  have hsq_ge : BBias ≤ c.sq.lo := le_trans (Nat.le_add_right _ _) hsq_lo
  have hadd : addSafeB c.sq c.sq = true := by
    unfold addSafeB; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hsub : subSafeB (c.sq.add c.sq) one = true := by
    unfold subSafeB BInt.add one; dsimp only; simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hB : BScale ≤ BBias := by norm_num [BScale, BBias]
    omega
  have hsafe : cosDoubleCheck c = true := by
    unfold cosDoubleCheck inSafeBoxB
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hs.1, hs.2⟩, hadd⟩, hsub⟩
  have hB : BScale ≤ BBias := by norm_num [BScale, BBias]
  refine ⟨hsafe, ?_, ?_, ?_⟩
  · unfold cosDouble BInt.sub BInt.add one; dsimp only
    exact Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.sub_le_sub_right (Nat.add_le_add hsq_le hsq_le) BBias) BBias) (BBias + BScale)
  · unfold cosDouble BInt.sub BInt.add one; dsimp only; omega
  · unfold cosDouble BInt.sub BInt.add one; dsimp only; omega

private theorem cosDouble_sym_step {c : BInt} {M K : ℕ}
    (hcle : c.lo ≤ c.hi)
    (hc1 : BBias - M ≤ c.lo) (hc2 : c.hi ≤ BBias + M) (hM99 : M ≤ 2 ^ 99)
    (hK : (M * M + (BScale - 1)) / BScale ≤ K) (hKB : 2 * K + BScale ≤ BBias) :
    cosDoubleCheck c = true ∧
    (cosDouble c).lo ≤ (cosDouble c).hi ∧
    BBias - (2 * K + BScale) ≤ (cosDouble c).lo ∧
    (cosDouble c).hi ≤ BBias + (2 * K + BScale) := by
  have hm := mul_sym_bound hcle hcle hc1 hc2 hc1 hc2 hM99 hM99 hK
  have hsq_le : c.sq.lo ≤ c.sq.hi := mul_le_endpoints
  have hadd : addSafeB c.sq c.sq = true := by
    unfold addSafeB; simp only [Bool.and_eq_true, decide_eq_true_eq]
    have h1 : BBias - K ≤ c.sq.lo := hm.2.2.1
    omega
  have hsub : subSafeB (c.sq.add c.sq) one = true := by
    unfold subSafeB BInt.add one; dsimp only; simp only [Bool.and_eq_true, decide_eq_true_eq]
    have h1 : BBias - K ≤ c.sq.lo := hm.2.2.1
    omega
  have hsafe : cosDoubleCheck c = true := by
    unfold cosDoubleCheck inSafeBoxB
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hm.1.1, hm.1.2⟩, hadd⟩, hsub⟩
  refine ⟨hsafe, ?_, ?_, ?_⟩
  · unfold cosDouble BInt.sub BInt.add one; dsimp only
    have h1 : BBias - K ≤ c.sq.lo := hm.2.2.1; omega
  · unfold cosDouble BInt.sub BInt.add one; dsimp only
    have h1 : BBias - K ≤ c.sq.lo := hm.2.2.1; omega
  · unfold cosDouble BInt.sub BInt.add one; dsimp only
    have h1 : BBias - K ≤ c.sq.lo := hm.2.2.1; have h2 : c.sq.hi ≤ BBias + K := hm.2.2.2; omega

theorem encloses_cosB_of_range {x : BInt} {v : ℝ}
    (hx : x.Encloses v) (hr : cosRangeOk x = true) :
    (cosB x).Encloses (Real.cos v) := by
  unfold cosRangeOk at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  have hxle := lo_le_hi_of_encloses hx
  have hd32 := divNat_range_step (a := x) (M := 63 * (BScale / 10)) (k := 32) (by norm_num) hr.1 hr.2
    (by norm_num [BScale, BBias])
  have hr_bd : BBias - BScale / 5 ≤ (x.divNat 32).lo ∧ (x.divNat 32).hi ≤ BBias + BScale / 5 := by
    have h1 : (63 * (BScale / 10) + 32 - 1) / 32 ≤ BScale / 5 := by norm_num [BScale]
    exact ⟨le_trans (Nat.sub_le_sub_left h1 BBias) hd32.2.1, le_trans hd32.2.2 (Nat.add_le_add_left h1 BBias)⟩
  set r := x.divNat 32
  have hrle : r.lo ≤ r.hi := divNat_le_endpoints hxle
  have hr2_m := mul_sym_bound hrle hrle hr_bd.1 hr_bd.2 hr_bd.1 hr_bd.2
    (by norm_num [BScale]) (by norm_num [BScale]) (K := BScale / 20) (by norm_num [BScale])
  set r2 := r.sq
  have hr2_le : r2.lo ≤ r2.hi := mul_le_endpoints
  have hstep : ∀ (s : BInt) (k : ℕ), 2 ≤ k → k ≤ 240 →
      s.lo ≤ s.hi →
      BBias - 2 * BScale ≤ s.lo → s.hi ≤ BBias + 2 * BScale →
      stepCosSafe r2 s k = true ∧
      (one.sub ((r2.mul s).divNat k)).lo ≤ (one.sub ((r2.mul s).divNat k)).hi ∧
      BBias + BScale - BScale / 16 ≤ (one.sub ((r2.mul s).divNat k)).lo ∧
      (one.sub ((r2.mul s).divNat k)).hi ≤ BBias + BScale + BScale / 16 := by
    intro s k hk hk240 hsle hs1 hs2
    have hm := mul_sym_bound hr2_le hsle hr2_m.2.2.1 hr2_m.2.2.2 hs1 hs2
      (by norm_num [BScale]) (by norm_num [BScale]) (K := BScale / 9) (by norm_num [BScale])
    have hdiv := divNat_range_step (a := r2.mul s) (M := BScale / 9) (k := k)
      (by omega) hm.2.2.1 hm.2.2.2 (by
        have h1 : BScale / 9 + 240 ≤ BBias := by norm_num [BScale, BBias]
        have h2 : BBias * 2 ≤ BBias * k := Nat.mul_le_mul_left BBias hk
        omega)
    have hdiv_le : (BScale / 9 + k - 1) / k ≤ BScale / 16 := by
      apply Nat.div_le_of_le_mul
      have h1 : 2 * (BScale / 16) ≤ k * (BScale / 16) := Nat.mul_le_mul_right _ hk
      have h2 : BScale / 9 + 240 ≤ 2 * (BScale / 16) := by norm_num [BScale]
      omega
    have hd1 := le_trans (Nat.sub_le_sub_left hdiv_le BBias) hdiv.2.1
    have hd2 := le_trans hdiv.2.2 (Nat.add_le_add_left hdiv_le BBias)
    have hdle := divNat_le_endpoints (a := r2.mul s) (k := k) mul_le_endpoints
    have hsubSafe : subSafeB one ((r2.mul s).divNat k) = true := by
      unfold subSafeB one; dsimp only; simp only [Bool.and_eq_true, decide_eq_true_eq]
      have : BScale / 16 ≤ BScale := by norm_num [BScale]
      omega
    have hsafe : stepCosSafe r2 s k = true := by
      unfold stepCosSafe inSafeBoxB
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨hm.1.1, hm.1.2⟩, ⟨hm.2.1.1, hm.2.1.2⟩⟩, hdiv.1⟩, hsubSafe⟩
    refine ⟨hsafe, ?_, ?_, ?_⟩ <;> (unfold BInt.sub one; dsimp only; omega)
  have h2_of : ∀ s : BInt,
      BBias + BScale - BScale / 16 ≤ s.lo → s.hi ≤ BBias + BScale + BScale / 16 →
      BBias - 2 * BScale ≤ s.lo ∧ s.hi ≤ BBias + 2 * BScale := by
    intro s h1 h2
    have hbd : BScale + BScale / 16 ≤ 2 * BScale := by norm_num [BScale]
    omega
  set s8 := one
  have hs8_init : s8.lo ≤ s8.hi ∧ BBias - 2 * BScale ≤ s8.lo ∧ s8.hi ≤ BBias + 2 * BScale := by
    unfold s8 one; dsimp only; norm_num [BScale, BBias]
  obtain ⟨hs8, hl7, ha7, hb7⟩ := hstep s8 240 (by norm_num) (by norm_num) hs8_init.1 hs8_init.2.1 hs8_init.2.2
  set s7 := one.sub ((r2.mul s8).divNat 240)
  obtain ⟨hs7, hl6, ha6, hb6⟩ := hstep s7 182 (by norm_num) (by norm_num) hl7 (h2_of _ ha7 hb7).1 (h2_of _ ha7 hb7).2
  set s6 := one.sub ((r2.mul s7).divNat 182)
  obtain ⟨hs6, hl5, ha5, hb5⟩ := hstep s6 132 (by norm_num) (by norm_num) hl6 (h2_of _ ha6 hb6).1 (h2_of _ ha6 hb6).2
  set s5 := one.sub ((r2.mul s6).divNat 132)
  obtain ⟨hs5, hl4, ha4, hb4⟩ := hstep s5 90 (by norm_num) (by norm_num) hl5 (h2_of _ ha5 hb5).1 (h2_of _ ha5 hb5).2
  set s4 := one.sub ((r2.mul s5).divNat 90)
  obtain ⟨hs4, hl3, ha3, hb3⟩ := hstep s4 56 (by norm_num) (by norm_num) hl4 (h2_of _ ha4 hb4).1 (h2_of _ ha4 hb4).2
  set s3 := one.sub ((r2.mul s4).divNat 56)
  obtain ⟨hs3, hl2, ha2, hb2⟩ := hstep s3 30 (by norm_num) (by norm_num) hl3 (h2_of _ ha3 hb3).1 (h2_of _ ha3 hb3).2
  set s2 := one.sub ((r2.mul s3).divNat 30)
  obtain ⟨hs2, hl1, ha1, hb1⟩ := hstep s2 12 (by norm_num) (by norm_num) hl2 (h2_of _ ha2 hb2).1 (h2_of _ ha2 hb2).2
  set s1 := one.sub ((r2.mul s2).divNat 12)
  obtain ⟨hs1, hl0, ha0, hb0⟩ := hstep s1 2 (by norm_num) (by norm_num) hl1 (h2_of _ ha1 hb1).1 (h2_of _ ha1 hb1).2
  set s0 := one.sub ((r2.mul s1).divNat 2)
  have hcos16ok : cosSmall16Check r = true := by
    unfold cosSmall16Check inSafeBoxB
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr_bd.1, hr_bd.2⟩, ⟨hr2_m.1.1, hr2_m.1.2⟩⟩, hs8⟩, hs7⟩, hs6⟩, hs5⟩, hs4⟩, hs3⟩, hs2⟩, hs1⟩, ?_⟩
    have : BScale / 16 + 1 ≤ BBias + BScale := by norm_num [BScale, BBias]
    change 1 ≤ s0.lo; omega
  -- Tighten `s0`: `|r2| ≤ 1/20`, `|s1| ≤ 17/16`, so `|r2 * s1 / 2| ≤ 17/640 < 2/64`!
  have hs1_sym : BBias - 17 * (BScale / 16) ≤ s1.lo ∧ s1.hi ≤ BBias + 17 * (BScale / 16) := by
    have h1 : BBias - 17 * (BScale / 16) ≤ BBias + BScale - BScale / 16 := by norm_num [BScale, BBias]
    have h2 : BBias + BScale + BScale / 16 = BBias + 17 * (BScale / 16) := by norm_num [BScale, BBias]
    exact ⟨le_trans h1 ha1, le_trans hb1 (le_of_eq h2)⟩
  have hm0 := mul_sym_bound hr2_le hl1 hr2_m.2.2.1 hr2_m.2.2.2 hs1_sym.1 hs1_sym.2
    (by norm_num [BScale]) (by norm_num [BScale]) (K := 4 * (BScale / 64)) (by norm_num [BScale])
  have hd0 := divNat_range_step (a := r2.mul s1) (M := 4 * (BScale / 64)) (k := 2) (by norm_num)
    hm0.2.2.1 hm0.2.2.2 (by norm_num [BScale, BBias])
  have hd0_le : (4 * (BScale / 64) + 2 - 1) / 2 + 1 ≤ 3 * (BScale / 64) := by norm_num [BScale]
  have hd0a : BBias + 1 - 3 * (BScale / 64) ≤ ((r2.mul s1).divNat 2).lo := by
    have h1 := hd0.2.1; omega
  have hd0b : ((r2.mul s1).divNat 2).hi + 1 ≤ BBias + 3 * (BScale / 64) := by
    have h2 := hd0.2.2; omega
  set c0 := cosSmall16 r
  have hc0_le : c0.lo ≤ c0.hi := lo_le_hi_of_encloses
    (encloses_cosSmall16 (by simpa using encloses_divNat_of_true hx hd32.1) hcos16ok)
  have hc0_lo' : BBias + 61 * (BScale / 64) ≤ c0.lo := by
    have h61 : 61 * (BScale / 64) + 3 * (BScale / 64) ≤ BScale := by norm_num [BScale]
    have hB : 3 * (BScale / 64) ≤ BBias := by norm_num [BScale, BBias]
    change BBias + 61 * (BScale / 64) ≤ (s0.widen 1).lo
    unfold s0 widen BInt.sub one; dsimp only; omega
  have hc0_hi' : c0.hi ≤ BBias + 67 * (BScale / 64) := by
    have h67 : BScale + 3 * (BScale / 64) ≤ 67 * (BScale / 64) := by norm_num [BScale]
    have hB : 3 * (BScale / 64) ≤ BBias := by norm_num [BScale, BBias]
    change (s0.widen 1).hi ≤ BBias + 67 * (BScale / 64)
    unfold s0 widen BInt.sub one; dsimp only; omega
  obtain ⟨hd1, hc1_le, hc1_lo, hc1_hi⟩ := cosDouble_pos_step hc0_le hc0_lo' hc0_hi' (by norm_num [BScale])
  set c1 := cosDouble c0
  have hc1_lo' : BBias + 52 * (BScale / 64) ≤ c1.lo := le_trans (by norm_num [BScale, BBias]) hc1_lo
  have hc1_hi' : c1.hi ≤ BBias + 77 * (BScale / 64) := le_trans hc1_hi (by norm_num [BScale, BBias])
  obtain ⟨hd2, hc2_le, hc2_lo, hc2_hi⟩ := cosDouble_pos_step hc1_le hc1_lo' hc1_hi' (by norm_num [BScale])
  set c2 := cosDouble c1
  have hc2_lo' : BBias + 0 ≤ c2.lo := le_trans (by norm_num [BScale, BBias]) hc2_lo
  have hc2_hi' : c2.hi ≤ BBias + 2 * BScale := le_trans hc2_hi (by norm_num [BScale, BBias])
  obtain ⟨hd3, hc3_le, hc3_lo, hc3_hi⟩ := cosDouble_pos_step hc2_le hc2_lo' hc2_hi' (by norm_num [BScale])
  set c3 := cosDouble c2
  have hc3_lo' : BBias - 8 * BScale ≤ c3.lo := le_trans (by norm_num [BScale, BBias]) hc3_lo
  have hc3_hi' : c3.hi ≤ BBias + 8 * BScale := le_trans hc3_hi (by norm_num [BScale, BBias])
  obtain ⟨hd4, hc4_le, hc4_lo, hc4_hi⟩ := cosDouble_sym_step hc3_le hc3_lo' hc3_hi'
    (by norm_num [BScale]) (K := 65 * BScale) (by norm_num [BScale]) (by norm_num [BScale, BBias])
  set c4 := cosDouble c3
  obtain ⟨hd5, _, _, _⟩ := cosDouble_sym_step hc4_le hc4_lo hc4_hi
    (by norm_num [BScale]) (K := 17500 * BScale) (by norm_num [BScale]) (by norm_num [BScale, BBias])
  have hchk : cosBCheck x = true := by
    unfold cosBCheck
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨hd32.1, hcos16ok⟩, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩
  exact encloses_cosB hx hchk

#print axioms encloses_expB_of_range
#print axioms encloses_coshB_of_range
#print axioms encloses_expB4_of_range
#print axioms encloses_logWitnessFast
#print axioms encloses_cosB_of_range

end BInt
end VortexM2
