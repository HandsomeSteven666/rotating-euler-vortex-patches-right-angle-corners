import VortexM2.CedarModels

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

/-- A list of coefficient words, in both orders. -/
structure Chunk where
  len : ℕ
  fwd : ℤ
  rev : ℤ
  cost : ℤ

def empty : Chunk := ⟨0,0,0,0⟩
def leaf (h : Block) : Chunk := ⟨1,h.word,h.word,h.cost⟩

def merge (k : ℕ) (s t : Chunk) : Chunk :=
  ⟨s.len+t.len,s.fwd+bump k s.len*t.fwd,t.rev+bump k t.len*s.rev,s.cost+t.cost⟩

def flat (k : ℕ) (f : Poly → Block) : Grid → Chunk
  | [] => empty
  | p::q => merge k (leaf (f p)) (flat k f q)

def tree (k : ℕ) (f : Poly → Block) : ℕ → Grid → Chunk
  | 0, v => flat k f v
  | n+1, v =>
    let j := v.length/2
    merge k (tree k f n (v.take j)) (tree k f n (v.drop j))

theorem bump_add (k a b : ℕ) : bump k (a+b) = bump k a*bump k b := by
  rw [Frond.bump_eq,Frond.bump_eq,Frond.bump_eq,pow_add]

theorem merge_assoc (k : ℕ) (s t r : Chunk) :
    merge k (merge k s t) r = merge k s (merge k t r) := by
  simp only [merge,bump_add,Nat.add_assoc,add_assoc]
  congr 1 <;> ring

theorem merge_empty (k : ℕ) (s : Chunk) : merge k empty s = s := by
  cases s
  simp [merge,empty,Frond.bump_eq]

theorem flat_len (k : ℕ) (f : Poly → Block) (v : Grid) :
    (flat k f v).len = v.length := by
  induction v with
  | nil => rfl
  | cons p q ih => simp [flat,merge,leaf,ih,Nat.add_comm]

theorem flat_append (k : ℕ) (f : Poly → Block) (p q : Grid) :
    flat k f (p++q) = merge k (flat k f p) (flat k f q) := by
  induction p with
  | nil => simp [flat,merge_empty]
  | cons a p ih => rw [List.cons_append,flat,ih,flat,merge_assoc]

theorem tree_eq (k : ℕ) (f : Poly → Block) (n : ℕ) (v : Grid) :
    tree k f n v = flat k f v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp only [tree,ih,← flat_append,List.take_append_drop]

end
end VortexM2.Pine
