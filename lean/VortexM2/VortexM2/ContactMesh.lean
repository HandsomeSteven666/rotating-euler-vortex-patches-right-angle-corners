import VortexM2.ContactReal

/-! Check the aspect ratio separately so the original data are unchanged. -/
open Set
namespace VortexM2.Contact

def tight (b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | j+1, a, t =>
    let c := right (t%b)
    decide (7*c ≤ 10*a) && tight b j c (t/b)

def tightAll (s : ℕ) (ps : List Chunk) :=
  ps.all fun p => tight (radix s) p.count p.a p.data

set_option maxRecDepth 4096
open Fold5 in
theorem tight5 : tightAll scale chunks = true := by decide +kernel
open Fold6 in
theorem tight6 : tightAll scale chunks = true := by decide +kernel
open Fold7 in
theorem tight7 : tightAll scale chunks = true := by decide +kernel
open Fold8 in
theorem tight8 : tightAll scale chunks = true := by decide +kernel

structure Mesh where
  scale : ℕ
  margin : ℕ
  chunks : List Chunk

def mesh (m : ℕ) : Mesh :=
  if m = 5 then ⟨Fold5.scale,Fold5.margin,Fold5.chunks⟩
  else if m = 6 then ⟨Fold6.scale,Fold6.margin,Fold6.chunks⟩
  else if m = 7 then ⟨Fold7.scale,Fold7.margin,Fold7.chunks⟩
  else ⟨Fold8.scale,Fold8.margin,Fold8.chunks⟩

def Verified (v : Mesh) : Prop :=
  0 < v.scale ∧ Covered v.scale v.margin v.chunks ∧ tightAll v.scale v.chunks = true

theorem verified (m : ℕ) : Verified (mesh m) := by
  unfold mesh
  split
  · exact ⟨by decide,cover5,tight5⟩
  split
  · exact ⟨by decide,cover6,tight6⟩
  split
  · exact ⟨by decide,cover7,tight7⟩
  exact ⟨by decide,cover8,tight8⟩

theorem aspect {b n a t u v : ℕ} (h : Member b n a t u v) (ht : tight b n a t = true) :
    7*right v ≤ 10*u := by
  induction h with
  | head => exact of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
  | tail h ih => exact ih (Bool.and_eq_true_iff.mp ht).2

structure Record (v : Mesh) (u k : ℕ) : Prop where
  mem : ∃ p ∈ v.chunks, Member (radix v.scale) p.count p.a p.data u k
  increasing : u < right k
  lo : 0 < lower k
  hi : 0 < upper k

noncomputable def left (v : Mesh) (u : ℕ) := (u:ℝ)/v.scale
noncomputable def last (v : Mesh) (k : ℕ) := min Real.pi ((right k:ℝ)/v.scale)

theorem ratio {v : Mesh} {u k : ℕ} (h : Verified v) (hr : Record v u k) :
    0 < left v u ∧ 7*last v k ≤ 10*left v u := by
  obtain ⟨p,hp,hm⟩ := hr.mem
  have ha := aspect hm (List.all_eq_true.mp h.2.2 p hp)
  have hs : (0:ℝ) < v.scale := by exact_mod_cast h.1
  have hu : 0 < u := by have := hr.increasing; omega
  refine ⟨div_pos (by exact_mod_cast hu) hs,?_⟩
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 7)).trans
  rw [left,← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ha) hs.le

theorem cover (m : ℕ) {d : ℝ} (hd : d ∈ Icc (Real.exp (-20)) Real.pi) :
    ∃ u k, Record (mesh m) u k ∧ d ∈ Icc (left (mesh m) u) (last (mesh m) k) := by
  obtain ⟨p,hp,u,k,hm,hu,h0,hl,hh,hx⟩ := (verified m).2.1 d hd
  exact ⟨u,k,⟨⟨p,hp,hm⟩,hu,h0.trans_le hl,h0.trans_le hh⟩,hx⟩

#print axioms tight6
#print axioms cover
end VortexM2.Contact
