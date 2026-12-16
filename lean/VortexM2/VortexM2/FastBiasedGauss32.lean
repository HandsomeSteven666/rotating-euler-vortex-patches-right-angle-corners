import VortexM2.FastBiasedSound
import VortexM2.Gauss32WeightCompute
import VortexM2.RatPiPrecise

open Set Finset Polynomial
namespace VortexM2
namespace BInt

private theorem BScale_pos_real : (0 : ℝ) < (BScale : ℝ) := by
  unfold BScale; positivity

/-- Decidable check that a BInt encloses a rational number q : ℚ. -/
def enclosesRatCheck (x : BInt) (q : ℚ) : Bool :=
  let lhs : ℤ := ((x.lo : ℤ) - (BBias : ℤ)) * (q.den : ℤ)
  let mid : ℤ := q.num * (BScale : ℤ)
  let rhs : ℤ := ((x.hi : ℤ) - (BBias : ℤ)) * (q.den : ℤ)
  decide (lhs ≤ mid ∧ mid ≤ rhs)

theorem encloses_of_ratCheck {x : BInt} {q : ℚ}
    (h : enclosesRatCheck x q = true) : x.Encloses (q : ℝ) := by
  unfold enclosesRatCheck at h
  simp only [decide_eq_true_eq] at h
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hS : (0 : ℝ) < (BScale : ℝ) := BScale_pos_real
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by rw [Rat.cast_def]
  have h1 : (((x.lo : ℤ) - (BBias : ℤ) : ℤ) : ℝ) * (q.den : ℝ) ≤ (q.num : ℝ) * (BScale : ℝ) := by
    exact_mod_cast h.1
  have h2 : (q.num : ℝ) * (BScale : ℝ) ≤ (((x.hi : ℤ) - (BBias : ℤ) : ℤ) : ℝ) * (q.den : ℝ) := by
    exact_mod_cast h.2
  push_cast at h1 h2
  constructor
  · unfold toReal
    rw [hq, div_le_div_iff₀ hS hden_pos]
    linarith
  · unfold toReal
    rw [hq, div_le_div_iff₀ hden_pos hS]
    linarith

/-- Decidable no-underflow check for BInt.add. -/
def addCheck (a b : BInt) : Bool :=
  decide (BBias ≤ a.lo + b.lo ∧ BBias ≤ a.hi + b.hi)

/-- Finite sum of BInt values over Fin n. -/
def sumFin {n : ℕ} (f : Fin n → BInt) : BInt :=
  (List.finRange n).foldl (fun acc i => add acc (f i)) zero

/-- No-underflow checker for sumFin. -/
def sumFinCheck {n : ℕ} (f : Fin n → BInt) : Bool :=
  ((List.finRange n).foldl (fun (st : BInt × Bool) i =>
    (add st.1 (f i), st.2 && addCheck st.1 (f i))) (zero, true)).2

private theorem foldl_add_sound {α : Type*} (l : List α) (f : α → BInt) (g : α → ℝ)
    (hf : ∀ a ∈ l, (f a).Encloses (g a)) (acc : BInt) (v : ℝ) (hacc : acc.Encloses v)
    (hchk : (l.foldl (fun (st : BInt × Bool) i =>
      (add st.1 (f i), st.2 && addCheck st.1 (f i))) (acc, true)).2 = true) :
    (l.foldl (fun a x => add a (f x)) acc).Encloses (v + (l.map g).sum) := by
  induction l generalizing acc v with
  | nil =>
    simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
    exact hacc
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, Bool.true_and] at hchk ⊢
    have hstep_ok : addCheck acc (f a) = true := by
      by_contra hfalse
      have hf0 : addCheck acc (f a) = false := by cases h : addCheck acc (f a) <;> simp_all
      rw [hf0] at hchk
      have hstay : ∀ (l' : List α) (b : BInt),
          (l'.foldl (fun (st : BInt × Bool) i =>
            (add st.1 (f i), st.2 && addCheck st.1 (f i))) (b, false)).2 = false := by
        intro l'
        induction l' with
        | nil => intro b; rfl
        | cons x xs ihx => intro b; simp only [List.foldl_cons, Bool.false_and]; exact ihx _
      rw [hstay] at hchk
      exact Bool.false_ne_true hchk
    rw [hstep_ok] at hchk
    unfold addCheck at hstep_ok
    simp only [decide_eq_true_eq] at hstep_ok
    have ha : (f a).Encloses (g a) := hf a (List.mem_cons_self ..)
    have ht : ∀ b ∈ t, (f b).Encloses (g b) := fun b hb => hf b (List.mem_cons_of_mem a hb)
    have hstep : (add acc (f a)).Encloses (v + g a) := encloses_add hacc ha hstep_ok.1 hstep_ok.2
    have hres := ih ht (add acc (f a)) (v + g a) hstep hchk
    simpa [add_assoc] using hres

theorem encloses_sumFin {n : ℕ} {f : Fin n → BInt} {g : Fin n → ℝ}
    (hf : ∀ i : Fin n, (f i).Encloses (g i))
    (hchk : sumFinCheck f = true) :
    (sumFin f).Encloses (∑ i : Fin n, g i) := by
  unfold sumFin
  have h := foldl_add_sound (List.finRange n) f g (fun a _ => hf a) zero 0 encloses_zero hchk
  rw [zero_add] at h
  have hsum : ((List.finRange n).map g).sum = ∑ i : Fin n, g i := by
    rw [← List.sum_toFinset _ (List.nodup_finRange n)]
    congr 1
    ext i
    simp
  rwa [hsum] at h

/-- 80-bit tight BInt enclosure for π and 2π. -/
def piB : BInt := ⟨1329227995788713825377443398861132569, 1329227995788713825377443398861132570⟩
def twoPiB : BInt := ⟨1329227995792511777851079737441920563, 1329227995792511777851079737441920564⟩

theorem piB_lo_le : (piB.lo : ℤ) - (BBias : ℤ) ≤
    (RatInterval.piPrecise.lo.num * (BScale : ℤ)) / (RatInterval.piPrecise.lo.den : ℤ) := by
  decide +kernel

theorem piB_sound : piB.Encloses Real.pi := by
  have hpi := RatInterval.encloses_piPrecise
  have h1 : toReal piB.lo ≤ (RatInterval.piPrecise.lo : ℝ) := by
    have hq : enclosesRatCheck ⟨piB.lo, piB.lo + 100000000000000000000000000⟩ RatInterval.piPrecise.lo = true := by
      decide +kernel
    exact (encloses_of_ratCheck hq).1
  have h2 : (RatInterval.piPrecise.hi : ℝ) ≤ toReal piB.hi := by
    have hq : enclosesRatCheck ⟨0, piB.hi⟩ RatInterval.piPrecise.hi = true := by
      decide +kernel
    exact (encloses_of_ratCheck hq).2
  exact ⟨h1.trans hpi.1, hpi.2.trans h2⟩

theorem twoPiB_sound : twoPiB.Encloses (2 * Real.pi) := by
  have hpi := RatInterval.encloses_piPrecise
  have h1 : toReal twoPiB.lo ≤ ((2 * RatInterval.piPrecise.lo : ℚ) : ℝ) := by
    have hq : enclosesRatCheck ⟨twoPiB.lo, twoPiB.lo + 100000000000000000000000000⟩ (2 * RatInterval.piPrecise.lo) = true := by
      decide +kernel
    exact (encloses_of_ratCheck hq).1
  have h2 : ((2 * RatInterval.piPrecise.hi : ℚ) : ℝ) ≤ toReal twoPiB.hi := by
    have hq : enclosesRatCheck ⟨0, twoPiB.hi⟩ (2 * RatInterval.piPrecise.hi) = true := by
      decide +kernel
    exact (encloses_of_ratCheck hq).2
  push_cast at h1 h2
  exact ⟨h1.trans (by linarith [hpi.1]), (by linarith [hpi.2] : 2 * Real.pi ≤ 2 * (RatInterval.piPrecise.hi : ℝ)).trans h2⟩

/-- 80-bit BInt enclosure for the 32 Gauss-Legendre nodes on [0, 1] via bitshift >> 48. -/
def gauss32NodeB (i : Fin 32) : BInt :=
  let n := gauss32DyadicNumerators.getD i.val 0
  let q := n / (2 ^ 48)
  ⟨BBias + q, BBias + q + 2⟩

theorem gauss32NodeB_sound (i : Fin 32) : (gauss32NodeB i).Encloses (gauss32Node i) := by
  have hbr := gauss32Node_bracket i
  let n := gauss32DyadicNumerators.getD i.val 0
  let q := n / (2 ^ 48)
  have hq1 : q * 2 ^ 48 ≤ n := Nat.div_mul_le_self n (2 ^ 48)
  have hq2 : n + 1 ≤ (q + 2) * 2 ^ 48 := by
    have hlt : n < (q + 1) * 2 ^ 48 := by
      rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add (by positivity : 0 < 2 ^ 48)
    have h1 : (q + 1) * 2 ^ 48 + 1 ≤ (q + 2) * 2 ^ 48 := by
      have : (2 ^ 48 : ℕ) ≥ 1 := by norm_num
      linarith
    omega
  have hS : (0 : ℝ) < (BScale : ℝ) := BScale_pos_real
  have hpow : ((2 : ℝ) ^ 128) = (BScale : ℝ) * ((2 : ℝ) ^ 48) := by
    unfold BScale; norm_num
  have hlo : toReal (BBias + q) ≤ (gauss32Bracket i 0 : ℝ) := by
    unfold toReal gauss32Bracket
    push_cast
    rw [add_sub_cancel_left, hpow, div_le_div_iff₀ hS (by positivity)]
    have hq1r : (q : ℝ) * (2 : ℝ) ^ 48 ≤ (n : ℝ) := by exact_mod_cast hq1
    nlinarith
  have hhi : (gauss32Bracket i 1 : ℝ) ≤ toReal (BBias + q + 2) := by
    unfold toReal gauss32Bracket
    push_cast
    rw [show (BBias : ℝ) + (q : ℝ) + 2 - (BBias : ℝ) = (q : ℝ) + 2 by ring,
      hpow, div_le_div_iff₀ (by positivity) hS]
    have hq2r : (n : ℝ) + 1 ≤ ((q : ℝ) + 2) * (2 : ℝ) ^ 48 := by exact_mod_cast hq2
    nlinarith
  exact ⟨hlo.trans hbr.1.le, hbr.2.le.trans hhi⟩

/-- Cleared-denominator integer polynomial coefficients for ∏ (2^128 * X - a). -/
def productCoeffs32Int : List ℕ → List ℤ
  | [] => List.ofFn (fun k : Fin 32 => if k.val = 0 then (1 : ℤ) else 0)
  | a :: as =>
    let v := productCoeffs32Int as
    List.ofFn (fun k : Fin 32 =>
      (if k.val = 0 then 0 else (2 ^ 128 : ℤ) * v.getD (k.val - 1) 0) - (a : ℤ) * v.getD k.val 0)

theorem productCoeffs32Int_sound (as : List ℕ) {k : ℕ} (hk : k < 32) :
    ((productCoeffs32Int as).getD k 0 : ℚ) =
      ((as.map (fun (a : ℕ) => (C (2 ^ 128 : ℚ) * X - C (a : ℚ) : ℚ[X]))).prod).coeff k := by
  induction as generalizing k with
  | nil =>
    rw [productCoeffs32Int, List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hk),
      List.getElem_ofFn]
    cases k <;> simp [coeff_one]
  | cons a as ih =>
    rw [productCoeffs32Int, List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hk),
      List.getElem_ofFn]
    simp only [Fin.val_mk, List.map_cons, List.prod_cons]
    rw [sub_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_C_mul]
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    cases k with
    | zero =>
      simp only [if_true, Int.cast_zero, zero_sub, coeff_X_mul_zero, mul_zero]
      rw [ih hk]
    | succ k =>
      simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one, coeff_X_mul, Int.cast_mul,
        Int.cast_pow, Int.cast_ofNat]
      rw [ih (by omega : k < 32), ih hk]

def gaussOtherNats (i : Fin 32) : List ℕ :=
  ((List.finRange 32).filter (fun j => j ≠ i)).map (fun j => gauss32DyadicNumerators.getD j.val 0)

def lcm32 : ℕ := 144403552893600

def gauss32NumInt (i : Fin 32) : ℤ :=
  let cs := productCoeffs32Int (gaussOtherNats i)
  (Finset.range 32).sum (fun k => cs.getD k 0 * ((lcm32 / (k + 1) : ℕ) : ℤ))

def gauss32DenInt (i : Fin 32) : ℤ :=
  let ni : ℤ := (gauss32DyadicNumerators.getD i.val 0 : ℤ)
  ((gaussOtherNats i).map (fun (a : ℕ) => ni - (a : ℤ))).prod

theorem lcm32_div_exact {k : ℕ} (hk : k < 32) :
    ((lcm32 / (k + 1) : ℕ) : ℚ) / (lcm32 : ℚ) = 1 / ((k : ℚ) + 1) := by
  have hdvd : (k + 1) ∣ lcm32 := by
    revert k
    decide +kernel
  have hmul : (lcm32 / (k + 1)) * (k + 1) = lcm32 := Nat.div_mul_cancel hdvd
  have hmulq : ((lcm32 / (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) = (lcm32 : ℚ) := by
    exact_mod_cast hmul
  have hlcm_ne : (lcm32 : ℚ) ≠ 0 := by norm_num [lcm32]
  have hk_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hlcm_ne, hk_ne]
  linarith

theorem gaussOtherNats_poly (i : Fin 32) :
    ((gaussOtherNats i).map (fun (a : ℕ) => (C (2 ^ 128 : ℚ) * X - C (a : ℚ) : ℚ[X]))).prod =
      C ((2 ^ 128 : ℚ) ^ (gaussOtherNats i).length) *
        ((gaussOtherNodesRat i).map fun a => (X - C a : ℚ[X])).prod := by
  let M : ℚ := 2 ^ 128
  have hmap : ∀ l : List (Fin 32),
      ((l.map (fun j => gauss32DyadicNumerators.getD j.val 0)).map
        (fun (a : ℕ) => (C M * X - C (a : ℚ) : ℚ[X]))).prod =
      C (M ^ l.length) *
        ((l.map gauss32ApproxNode).map fun a => (X - C a : ℚ[X])).prod := by
    intro l
    induction l with
    | nil => simp
    | cons j t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', map_mul]
      rw [ih]
      have hfac : (C M * X - C (gauss32DyadicNumerators.getD j.val 0 : ℚ) : ℚ[X]) =
          C M * (X - C (gauss32ApproxNode j)) := by
        unfold gauss32ApproxNode gauss32Bracket
        rw [mul_sub, ← map_mul]
        congr 2
        push_cast
        have hne : M ≠ 0 := by norm_num [M]
        dsimp only [M]
        field_simp [hne]
      rw [hfac]
      ring
  unfold gaussOtherNats gaussOtherNodesRat
  simpa only [List.length_map] using hmap ((List.finRange 32).filter (fun j => j ≠ i))

theorem gauss32DenInt_eq (i : Fin 32) :
    (gauss32DenInt i : ℚ) = ((2 ^ 128 : ℚ) ^ (gaussOtherNats i).length) * gauss32ApproxDen i := by
  let M : ℚ := 2 ^ 128
  have hlist : ∀ l : List (Fin 32),
      (((l.map (fun j => gauss32DyadicNumerators.getD j.val 0)).map
        (fun (a : ℕ) => (gauss32DyadicNumerators.getD i.val 0 : ℤ) - (a : ℤ))).prod : ℚ) =
      M ^ l.length * (l.map fun j => gauss32ApproxNode i - gauss32ApproxNode j).prod := by
    intro l
    induction l with
    | nil => simp
    | cons j t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      rw [ih]
      have hfac : ((gauss32DyadicNumerators.getD i.val 0 : ℚ) - (gauss32DyadicNumerators.getD j.val 0 : ℚ)) =
          M * (gauss32ApproxNode i - gauss32ApproxNode j) := by
        unfold gauss32ApproxNode gauss32Bracket
        push_cast
        have hne : M ≠ 0 := by norm_num [M]
        dsimp only [M]
        field_simp [hne]
      rw [hfac]
      ring
  unfold gauss32DenInt gaussOtherNats gauss32ApproxDen
  rw [List.length_map, hlist]
  congr 1
  let L := (List.finRange 32).filter (fun j => j ≠ i)
  have he : L.toFinset = Finset.univ.erase i := by ext j; simp [L]
  rw [← he, List.prod_toFinset _ ((List.nodup_finRange _).filter _)]

theorem gauss32WeightCompute_eq_int (i : Fin 32) :
    gauss32WeightCompute i = (gauss32NumInt i : ℚ) / ((lcm32 : ℚ) * (gauss32DenInt i : ℚ)) := by
  have hden_ne : gauss32ApproxDen i ≠ 0 := by
    have h := gauss32ApproxDen_rat i
    intro hz
    rw [hz, abs_zero] at h
    norm_num at h
  have hpow_ne : ((2 ^ 128 : ℚ) ^ (gaussOtherNats i).length) ≠ 0 := by positivity
  have hlcm_ne : (lcm32 : ℚ) ≠ 0 := by norm_num [lcm32]
  rw [gauss32WeightCompute_sound]
  unfold gauss32ApproxWeight gauss32NumInt
  rw [gauss32ApproxBasisRat_formula, gauss32DenInt_eq]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hklt : k < 32 := Finset.mem_range.mp hk
  rw [productCoeffs32Int_sound _ hklt, gaussOtherNats_poly, coeff_C_mul, coeff_C_mul]
  have hdiv := lcm32_div_exact hklt
  have h1 : (((lcm32 / (k + 1) : ℕ) : ℚ) / (lcm32 : ℚ)) = 1 / ((k : ℚ) + 1) := hdiv
  calc
    (gauss32ApproxDen i)⁻¹ *
        ((gaussOtherNodesRat i).map fun a => (X - C a : ℚ[X])).prod.coeff k / ((k : ℚ) + 1)
      = ((gaussOtherNodesRat i).map fun a => (X - C a : ℚ[X])).prod.coeff k *
          (1 / ((k : ℚ) + 1)) / gauss32ApproxDen i := by ring
    _ = ((gaussOtherNodesRat i).map fun a => (X - C a : ℚ[X])).prod.coeff k *
          (((lcm32 / (k + 1) : ℕ) : ℚ) / (lcm32 : ℚ)) / gauss32ApproxDen i := by rw [← h1]
    _ = (2 ^ 128 : ℚ) ^ (gaussOtherNats i).length *
          ((gaussOtherNodesRat i).map fun a => (X - C a : ℚ[X])).prod.coeff k *
          ((lcm32 / (k + 1) : ℕ) : ℚ) /
          ((lcm32 : ℚ) * ((2 ^ 128 : ℚ) ^ (gaussOtherNats i).length * gauss32ApproxDen i)) := by
        field_simp [hpow_ne, hden_ne, hlcm_ne]
        ring

/-- Precomputed 80-bit BInt enclosures for all 32 Gauss-Legendre weights on [0, 1]. -/
def gauss32WeightBList : List BInt := [
  ⟨1329227995784920115393236187318606864, 1329227995784920115393236187318848650⟩,
  ⟨1329227995784925710171801456350348882, 1329227995784925710171801456350590669⟩,
  ⟨1329227995784931221465489914194052828, 1329227995784931221465489914194294614⟩,
  ⟨1329227995784936590182713802219150905, 1329227995784936590182713802219392691⟩,
  ⟨1329227995784941765615369784811606667, 1329227995784941765615369784811848453⟩,
  ⟨1329227995784946699339103322055108726, 1329227995784946699339103322055350512⟩,
  ⟨1329227995784951345261710500330821842, 1329227995784951345261710500331063628⟩,
  ⟨1329227995784955659996116445259219143, 1329227995784955659996116445259460929⟩,
  ⟨1329227995784959603253026415725854709, 1329227995784959603253026415726096495⟩,
  ⟨1329227995784963138213583682714971982, 1329227995784963138213583682715213768⟩,
  ⟨1329227995784966231871946927023802274, 1329227995784966231871946927024044060⟩,
  ⟨1329227995784968855342995203571012214, 1329227995784968855342995203571254000⟩,
  ⟨1329227995784970984131821920846211015, 1329227995784970984131821920846452801⟩,
  ⟨1329227995784972598362344562286349741, 1329227995784972598362344562286591528⟩,
  ⟨1329227995784973682962836426006194485, 1329227995784973682962836426006436271⟩,
  ⟨1329227995784974227806623728357619740, 1329227995784974227806623728357861526⟩,
  ⟨1329227995784974227806623728357619740, 1329227995784974227806623728357861526⟩,
  ⟨1329227995784973682962836426006194485, 1329227995784973682962836426006436271⟩,
  ⟨1329227995784972598362344562286349741, 1329227995784972598362344562286591528⟩,
  ⟨1329227995784970984131821920846211015, 1329227995784970984131821920846452801⟩,
  ⟨1329227995784968855342995203571012214, 1329227995784968855342995203571254000⟩,
  ⟨1329227995784966231871946927023802274, 1329227995784966231871946927024044060⟩,
  ⟨1329227995784963138213583682714971982, 1329227995784963138213583682715213768⟩,
  ⟨1329227995784959603253026415725854709, 1329227995784959603253026415726096495⟩,
  ⟨1329227995784955659996116445259219143, 1329227995784955659996116445259460929⟩,
  ⟨1329227995784951345261710500330821842, 1329227995784951345261710500331063628⟩,
  ⟨1329227995784946699339103322055108726, 1329227995784946699339103322055350512⟩,
  ⟨1329227995784941765615369784811606667, 1329227995784941765615369784811848453⟩,
  ⟨1329227995784936590182713802219150905, 1329227995784936590182713802219392691⟩,
  ⟨1329227995784931221465489914194052828, 1329227995784931221465489914194294614⟩,
  ⟨1329227995784925710171801456350348882, 1329227995784925710171801456350590669⟩,
  ⟨1329227995784920115393236187318606864, 1329227995784920115393236187318848650⟩
]

def gauss32WeightB (i : Fin 32) : BInt := gauss32WeightBList.getD i.val zero

def gauss32WeightBCheck (i : Fin 32) : Bool :=
  let w := gauss32WeightB i
  let d := gauss32DenInt i
  let n := gauss32NumInt i
  let dAbs : ℤ := if 0 < d then d else -d
  let nSig : ℤ := if 0 < d then n else -n
  let denPos : ℤ := (lcm32 : ℤ) * dAbs
  let E : ℤ := 10000000000000000000
  decide (0 < denPos ∧
    ((w.lo : ℤ) - (BBias : ℤ)) * (denPos * E) ≤ (nSig * E - denPos) * (BScale : ℤ) ∧
    (nSig * E + denPos) * (BScale : ℤ) ≤ ((w.hi : ℤ) - (BBias : ℤ)) * (denPos * E))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem gauss32WeightBCheck_all : ∀ i : Fin 32, gauss32WeightBCheck i = true := by
  intro i
  fin_cases i <;> decide +kernel

theorem gauss32WeightB_sound (i : Fin 32) : (gauss32WeightB i).Encloses (gauss32Weight i) := by
  have hc := gauss32WeightBCheck_all i
  unfold gauss32WeightBCheck at hc
  simp only [decide_eq_true_eq] at hc
  rcases hc with ⟨hdenPos, hlo, hhi⟩
  have hcl := gauss32WeightCompute_close i
  rw [gauss32WeightCompute_eq_int i] at hcl
  have hS : (0 : ℝ) < (BScale : ℝ) := BScale_pos_real
  let d := gauss32DenInt i
  let n := gauss32NumInt i
  let dAbs : ℤ := if 0 < d then d else -d
  let nSig : ℤ := if 0 < d then n else -n
  let denPos : ℤ := (lcm32 : ℤ) * dAbs
  have hdp_pos : (0 : ℝ) < (denPos : ℝ) := by exact_mod_cast hdenPos
  have hfrac : ((n : ℚ) / ((lcm32 : ℚ) * (d : ℚ)) : ℝ) = (nSig : ℝ) / (denPos : ℝ) := by
    push_cast
    by_cases hd : 0 < d
    · simp only [dAbs, nSig, denPos, if_pos hd]; push_cast; rfl
    · simp only [dAbs, nSig, denPos, if_neg hd]; push_cast; ring
  push_cast at hcl
  have hfrac' : (n : ℝ) / ((lcm32 : ℝ) * (d : ℝ)) = (nSig : ℝ) / (denPos : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] using hfrac
  rw [hfrac'] at hcl
  have habs := abs_le.mp hcl
  have hloR : (((gauss32WeightB i).lo : ℝ) - (BBias : ℝ)) * ((denPos : ℝ) * 10 ^ 19) ≤
      ((nSig : ℝ) * 10 ^ 19 - (denPos : ℝ)) * (BScale : ℝ) := by
    have htmp : ((((gauss32WeightB i).lo : ℤ) - (BBias : ℤ)) * (denPos * 10000000000000000000) : ℝ) ≤
        ((nSig * 10000000000000000000 - denPos) * (BScale : ℤ) : ℝ) := by exact_mod_cast hlo
    push_cast at htmp
    norm_num at htmp ⊢
    linarith
  have hhiR : ((nSig : ℝ) * 10 ^ 19 + (denPos : ℝ)) * (BScale : ℝ) ≤
      (((gauss32WeightB i).hi : ℝ) - (BBias : ℝ)) * ((denPos : ℝ) * 10 ^ 19) := by
    have htmp : ((nSig * 10000000000000000000 + denPos) * (BScale : ℤ) : ℝ) ≤
        ((((gauss32WeightB i).hi : ℤ) - (BBias : ℤ)) * (denPos * 10000000000000000000) : ℝ) := by
      exact_mod_cast hhi
    push_cast at htmp
    norm_num at htmp ⊢
    linarith
  constructor
  · unfold toReal
    have h1 : (((gauss32WeightB i).lo : ℝ) - (BBias : ℝ)) / (BScale : ℝ) ≤
        (nSig : ℝ) / (denPos : ℝ) - 1 / 10 ^ 19 := by
      rw [div_le_iff₀ hS]
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < (denPos : ℝ) * 10 ^ 19)).mpr hloR
      have heq : ((nSig : ℝ) * 10 ^ 19 - (denPos : ℝ)) * (BScale : ℝ) / ((denPos : ℝ) * 10 ^ 19) =
          ((nSig : ℝ) / (denPos : ℝ) - 1 / 10 ^ 19) * (BScale : ℝ) := by
        field_simp [hdp_pos.ne']
      linarith
    linarith [habs.2]
  · unfold toReal
    have h2 : (nSig : ℝ) / (denPos : ℝ) + 1 / 10 ^ 19 ≤
        (((gauss32WeightB i).hi : ℝ) - (BBias : ℝ)) / (BScale : ℝ) := by
      rw [le_div_iff₀ hS]
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (denPos : ℝ) * 10 ^ 19)).mpr hhiR
      have heq : ((nSig : ℝ) * 10 ^ 19 + (denPos : ℝ)) * (BScale : ℝ) / ((denPos : ℝ) * 10 ^ 19) =
          ((nSig : ℝ) / (denPos : ℝ) + 1 / 10 ^ 19) * (BScale : ℝ) := by
        field_simp [hdp_pos.ne']
      linarith
    linarith [habs.1]

#print axioms piB_sound
#print axioms twoPiB_sound
#print axioms gauss32NodeB_sound
#print axioms gauss32WeightB_sound

end BInt
end VortexM2
