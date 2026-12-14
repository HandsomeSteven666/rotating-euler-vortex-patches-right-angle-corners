import VortexM2.M5To8CoveragePureCert
import VortexM2.EndpointTailM5To8
import Mathlib.Data.Real.Pi.Bounds

namespace VortexM2.Contact
open Set

/-- Membership of a decoded row in a chunk. a is its actual left endpoint.
The next record begins exactly at the previous right endpoint. -/
inductive Member (base : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | head {n a data} : Member base (n+1) a data a (data % base)
  | tail {n a data u v} :
      Member base n (right (data % base)) (data / base) u v →
      Member base (n+1) a data u v

private theorem scan_cover {b m c n a t : ℕ} {x : ℝ}
    (h : scan b m c n a t = true) (hn : 0 < n) (hl : a ≤ x) (hu : x ≤ c) :
    ∃ u v, Member b n a t u v ∧ u < right v ∧ m ≤ lower v ∧ m ≤ upper v ∧
      u ≤ x ∧ x ≤ right v := by
  induction n generalizing a t with
  | zero => omega
  | succ n ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases le_or_gt x (right (t%b) : ℝ) with hle | hgt
    · exact ⟨_,_,.head,h.1.1,h.1.2.1,h.1.2.2,hl,hle⟩
    have hp : 0 < n := by
      by_contra! hh
      have ht := h.2
      rw [Nat.eq_zero_of_le_zero hh,scan,Bool.and_eq_true,beq_iff_eq] at ht
      rw [ht.1] at hgt
      exact not_lt_of_ge hu hgt
    obtain ⟨u,v,hv,hh⟩ := ih h.2 hp hgt.le
    exact ⟨u,v,.tail hv,hh⟩

private theorem find_chunk {a c : ℕ} {x : ℝ} {ps : List Chunk}
    (h : chain c a ps = true) (hl : a < x) (hr : x ≤ c) :
    ∃ p ∈ ps, p.a < x ∧ x ≤ p.c := by
  induction ps generalizing a with
  | nil =>
    simp only [chain,beq_iff_eq] at h
    exact False.elim ((not_lt_of_ge hr) (h ▸ hl))
  | cons p ps ih =>
    simp only [chain,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    rcases le_or_gt x (p.c:ℝ) with hu | hu
    · exact ⟨p,List.mem_cons_self,by rwa [h.1.1] at hl,hu⟩
    obtain ⟨q,hq,he⟩ := ih h.2 hu
    exact ⟨q,List.mem_cons_of_mem _ hq,he⟩

/-- Only the last symbolic pi endpoint is padded. Always clip to the
physical observer interval before applying any contact estimate. -/
def Covered (s m : ℕ) (ps : List Chunk) : Prop :=
  ∀ x ∈ Icc (Real.exp (-20)) Real.pi, ∃ p ∈ ps, ∃ u v,
    Member (radix s) p.count p.a p.data u v ∧ u < right v ∧
    0 < m ∧ m ≤ lower v ∧ m ≤ upper v ∧
    x ∈ Icc ((u:ℝ)/s) (min Real.pi ((right v:ℝ)/s))

theorem covered {s a limit count m : ℕ} {ps : List Chunk}
    (h : complete s a limit count m ps = true)
    (ha : (limit:ℝ)/s ≤ 206115300/100000000000000000)
    (hz : (3.14159265358979323847:ℝ) ≤ (stop s:ℝ)/s) : Covered s m ps := by
  simp only [complete,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs,hm,hal,_⟩,hc⟩,hok⟩ := h
  have hsp : 0 < (s:ℝ) := by exact_mod_cast hs
  intro x hx
  have hl : (a:ℝ)/s < x := (div_le_div_of_nonneg_right (by exact_mod_cast hal) hsp.le).trans_lt
    ((ha.trans_lt exp_neg_twenty_gt).trans_le hx.1)
  have hr : x ≤ (stop s:ℝ)/s := hx.2.trans (Real.pi_lt_d20.le.trans hz)
  obtain ⟨p,hp,hl',hr'⟩ := find_chunk hc ((div_lt_iff₀ hsp).mp hl) ((le_div_iff₀ hsp).mp hr)
  have hh := List.all_eq_true.mp hok p hp
  simp only [chunkOK,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨u,v,hv,hu,h₁,h₂,h₃,h₄⟩ := scan_cover hh.2 hh.1 hl'.le hr'
  exact ⟨p,hp,u,v,hv,hu,hm,h₁,h₂,(div_le_iff₀ hsp).mpr h₃,
    le_min hx.2 ((le_div_iff₀ hsp).mpr h₄)⟩

open Fold5 in
theorem cover5 : Covered scale margin chunks :=
  covered verified (by norm_num [limit,scale]) (by norm_num [stop,scale])
#print axioms cover5

open Fold6 in
theorem cover6 : Covered scale margin chunks :=
  covered verified (by norm_num [limit,scale]) (by norm_num [stop,scale])
#print axioms cover6

open Fold7 in
theorem cover7 : Covered scale margin chunks :=
  covered verified (by norm_num [limit,scale]) (by norm_num [stop,scale])
#print axioms cover7

open Fold8 in
theorem cover8 : Covered scale margin chunks :=
  covered verified (by norm_num [limit,scale]) (by norm_num [stop,scale])
#print axioms cover8

end VortexM2.Contact
