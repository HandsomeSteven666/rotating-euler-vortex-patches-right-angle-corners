import VortexM2.PackedCertKernel
import VortexM2.PackedRowSound

namespace VortexM2.FiniteCert
open Packed

private theorem encode_ok {x : Int} (h : inRange x = true) :
    encode x < radix ∧ Int.ofNat (encode x) - Int.ofNat bias = x := by
  simp only [inRange, decide_eq_true_eq, Int.ofNat_eq_coe, bias] at h
  simp only [encode, radix, bias, Int.ofNat_eq_coe]
  norm_num at h ⊢
  omega

private theorem linked {r : List Int} {qs : List Nat}
    (hr : r.all inRange = true) (hq : valid (pair 0 qs) 128 = true) :
    valid (link r qs) 128 = true := by
  have aux (l : List Int) (q : List Nat) (hl : l.all inRange = true)
      (ha : (pair 0 q).all (fun t => decide (t.1 < radix) && wordsOK t.2 128) = true) :
      (link l q).length ≤ (pair 0 q).length ∧
      (link l q).all (fun t => decide (t.1 < radix) && wordsOK t.2 128) = true := by
    induction l generalizing q with
    | nil => simp [link]
    | cons x xs ih =>
      cases q with
      | nil => simp [link, pair]
      | cons y ys =>
        simp only [List.all_cons, Bool.and_eq_true, pair, Nat.zero_div] at hl ha
        obtain ⟨hn,hok⟩ := ih ys hl.2 ha.2
        simp only [link, List.zipWith_cons_cons, List.length_cons, pair, Nat.zero_div,
          List.all_cons, Bool.and_eq_true]
        exact ⟨Nat.succ_le_succ hn, ⟨decide_eq_true (encode_ok hl.1).1, ha.1.2⟩, hok⟩
  unfold valid at hq ⊢
  rw [Bool.and_eq_true, decide_eq_true_eq] at hq ⊢
  obtain ⟨hn,ha⟩ := aux r qs hr hq.2
  exact ⟨hn.trans hq.1,ha⟩

private theorem signed_dot {r : List Int} (qs : List Nat) (k : Nat) (hr : r.all inRange = true) :
    slow k (link r qs) = (r.zipWith (· * ·) (project qs k)).sum := by
  induction r generalizing qs with
  | nil => simp [link,slow]
  | cons x xs ih =>
    cases qs with
    | nil => simp [link,slow,project]
    | cons y ys =>
      rw [List.all_cons, Bool.and_eq_true] at hr
      simp only [link,project,List.map_cons,List.zipWith_cons_cons,List.sum_cons,slow,
        (encode_ok hr.1).2]
      exact congrArg (_ + ·) (ih ys hr.2)

/-- A check against the original (unmodified) signed column and row literals.
The packed representation does not enter the specification. -/
theorem Checked.product {d : Data} {b : Caps} {qs : List Nat} (h : Checked d b qs)
    {i k : Nat} (hi : i < 128) (hk : k < 128) :
    fast (link (row d i) qs) k = exactDot d i k := by
  have hr := entry h.rows i hi
  simp only [rowOK, Bool.and_eq_true] at hr
  have hc := entry h.cols k hk
  simp only [columnOK, decide_eq_true_eq] at hc
  rw [fast_eq_slow (linked hr.1.2 h.validQ), signed_dot qs k hr.1.2, exactDot, hc]

theorem Checked.lengths {d : Data} {b : Caps} {qs : List Nat} (h : Checked d b qs)
    {i : Nat} (hi : i < 128) :
    (row d i).length = 128 ∧ (col d i).length = 128 := by
  have hr := entry h.rows i hi
  have hc := entry h.cols i hi
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
  simp only [columnOK, decide_eq_true_eq] at hc
  exact ⟨hr.1.1, by rw [hc, project, List.length_map, h.len]⟩

/-- Precise integer conclusions on the original matrix entries. -/
structure Bounds (d : Data) (b : Caps) (i : Nat) : Prop where
  defect : defect24 d i (exactDot d i) < b.defect
  norm : rowNorm (row d i) ≤ b.norm
  mass : mass27 d i (exactDot d i) ≤ b.mass
  moment : moment30 d i (exactDot d i) ≤ b.weighted
  here : cell d i + moment30 d i (exactDot d i) ≤ b.localCap
  next : cell d (i+1) + moment30 d i (exactDot d i) ≤ b.localCap

theorem Checked.bounds {d : Data} {b : Caps} {qs : List Nat} (h : Checked d b qs)
    {i : Nat} (hi : i < 128) : Bounds d b i := by
  have hr := entry h.rows i hi
  simp only [rowOK, Bool.and_eq_true] at hr
  have hp := hr.2
  let p := fast (link (row d i) qs)
  have he : (List.range 128).map p = (List.range 128).map (exactDot d i) :=
    List.map_eq_map_iff.mpr fun k hk => h.product hi (List.mem_range.mp hk)
  have hd : midDefect i p = midDefect i (exactDot d i) := by
    unfold midDefect
    congr 1
    exact List.map_eq_map_iff.mpr fun k hk => by rw [show p k = _ from h.product hi (List.mem_range.mp hk)]
  change within d b i p = true at hp
  simp only [within, decide_eq_true_eq, defect24, hd, mass27, moment30, rc, he] at hp
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩

#print axioms Checked.product
#print axioms Checked.bounds
end VortexM2.FiniteCert
