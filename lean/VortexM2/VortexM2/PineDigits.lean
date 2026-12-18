import VortexM2.PineGrid

open Set hiding prod
namespace VortexM2.Pine
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y : ℝ} {Z W X Y : ℂ}

def digit (a : ℤ) := Cedar.scalar a

def read (k : ℕ) : ℕ → ℕ → Chunk
  | 0, _ => empty
  | n+1, z =>
    if z = 0 then empty else
    let f := 2^(z%128)
    let u := z/128%f
    let a := if u%2 = 0 then Int.ofNat (u/2) else Int.negSucc (u/2)
    merge k (leaf (digit a)) (read k n (z/128/f))

def line (k a i : ℕ) (s : Chunk) : Block :=
  ⟨a,0,bump k (a+i)*s.fwd + bump k (a+1-(i+s.len))*s.rev,2*s.cost⟩

def slow (k a i : ℕ) (p : Poly) : Block :=
  ⟨a,0,Frond.key k a i p,2*mass p⟩

theorem digits_len (k n z : ℕ) : (read k n z).len = (Graded.unpack n z).length := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [read,Graded.unpack]
    split
    · rfl
    simp only [merge,leaf,ih,List.length_cons,Nat.add_comm]

theorem line_ok (k a n z : ℕ) (hl : i+(Graded.unpack n z).length ≤ a+1) :
    line k a i (read k n z) = slow k a i (Graded.unpack n z) := by
  induction n generalizing z i with
  | zero => simp [line,empty,read,slow,Graded.unpack,Frond.key,mass]
  | succ n ih =>
    rw [read,Graded.unpack]
    rw [Graded.unpack] at hl
    split
    next he => simp [line,empty,slow,Frond.key,mass]
    next he =>
      simp only [if_neg he,List.length_cons] at hl
      let v := z/128/(2^(z%128))
      have ht := ih v (i:=i+1) (by unfold v;omega)
      have hw := congrArg Block.word ht
      have hc := congrArg Block.cost ht
      simp only [line,slow] at hw hc
      have hv : i+1+(read k n v).len ≤ a+1 := by
        rw [digits_len]
        unfold v
        omega
      simp only [line,slow,Frond.key,mass]
      congr 1
      · rw [align_word k a i (read k n v) _ hv,hw]
        simp only [digit,Cedar.scalar]
        ring
      · simp only [merge,leaf,digit,Cedar.scalar,mul_add]
        rw [hc]

theorem unpacked (k a n z : ℕ) (hl : n ≤ a+1) :
    line k a 0 (read k n z) = row k a false (Graded.unpack n z) := by
  have hh := (Frond.length n z).trans hl
  exact line_ok k a n z (by omega)

end
end VortexM2.Pine
