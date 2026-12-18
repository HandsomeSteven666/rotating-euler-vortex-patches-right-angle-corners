import VortexM2.PineDigits
import VortexM2.PineSquare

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

def words (k w a n : ℕ) : List ℕ → Chunk
  | [] => empty
  | z::v => merge (k*w) (leaf (line k a 0 (read k n z))) (words k w a n v)

def buffer (k w a n : ℕ) : ℕ → List ℕ → Chunk
  | 0, v => words k w a n v
  | r+1, v =>
    let j := v.length/2
    merge (k*w) (buffer k w a n r (v.take j)) (buffer k w a n r (v.drop j))

def fast (k w a b : ℕ) (v : List ℕ) :=
  frame k w a b 0 (buffer k w a (a+1) 5 v)

theorem words_eq (k w a : ℕ) (v : List ℕ) :
    words k w a (a+1) v =
      flat (k*w) (row k a false) (v.map (Graded.unpack (a+1))) := by
  induction v with
  | nil => rfl
  | cons z v ih => rw [words,List.map_cons,flat,unpacked _ _ _ _ le_rfl,ih]

theorem buffer_eq (k w a r : ℕ) (v : List ℕ) :
    buffer k w a (a+1) r v = flat (k*w) (row k a false) (v.map (Graded.unpack (a+1))) := by
  induction r generalizing v with
  | zero => exact words_eq _ _ _ _
  | succ r ih =>
    simp only [buffer,ih,← flat_append,← List.map_append,List.take_append_drop]

theorem fast_eq (k w a b : ℕ) (v : List ℕ) :
    fast k w a b v = grid k w a b false (v.map (Graded.unpack (a+1))) := by
  rw [fast,grid,tree_eq,buffer_eq]

def packed (w : ℕ) (v : List ℕ) := fast 208 w 56 36 v

def product (w : ℕ) (p q r : List ℕ) :=
  let a := packed w p
  let b := packed w q
  Block.plus 208 w (Block.plus 208 w (a.times a) (b.times b)) ((packed w r).scale (-(2^94)))

def trial (p q r : List ℕ) :=
  decide (p.length ≤ 37) && decide (q.length ≤ 37) && decide (r.length ≤ 37) &&
    Cedar.test 208 225 33525 (2^96) (product 225 p q r)

theorem trial_eq (p q r : List ℕ) : trial p q r = check p q r := by
  simp only [trial,product,packed,fast_eq]
  rfl

end
end VortexM2.Pine
