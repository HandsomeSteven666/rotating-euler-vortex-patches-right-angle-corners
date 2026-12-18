import VortexM2.PineTree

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

def frame (k w a b i : ℕ) (s : Chunk) : Block :=
  ⟨a,b,bump (k*w) (b+i)*s.fwd + bump (k*w) (b+1-(i+s.len))*s.rev,2*s.cost⟩

def grid (k w a b : ℕ) (d : Bool) (v : Grid) :=
  frame k w a b 0 (tree (k*w) (row k a d) 5 v)

theorem zero_ok (k w a b i : ℕ) :
    Cedar.Exact k w (frame k w a b i empty) (fun _ _ => 0) := by
  intro _
  refine ⟨[],?_,?_,?_,fun x y Z W _ _ => ?_⟩
  · simp [pack,frame,empty]
  · simp [mass,frame,empty]
  · trivial
  · simp [Cedar.eval]

theorem align_word (n b i : ℕ) (s : Chunk) (h : Block) (hl : i+1+s.len ≤ b+1) :
    bump n (b+i)*(merge n (leaf h) s).fwd +
      bump n (b+1-(i+(merge n (leaf h) s).len))*(merge n (leaf h) s).rev =
    h.word*(bump n (b+i)+bump n (b-i)) +
      (bump n (b+(i+1))*s.fwd+bump n (b+1-(i+1+s.len))*s.rev) := by
  simp only [merge,leaf]
  rw [show i+(1+s.len) = i+1+s.len by omega,
    show b-i = b+1-(i+1+s.len)+s.len by omega,
    bump_add n (b+1-(i+1+s.len)) s.len,
    show b+(i+1) = b+i+1 by omega,bump_add n (b+i) 1]
  ring

theorem frame_step {s : Chunk} (k w a b i : ℕ) (h : Block) (hx : h.dx = a)
    (hy : h.dy = 0) (hl : i+1+s.len ≤ b+1) :
    frame k w a b i (merge (k*w) (leaf h) s) =
      Block.plus k w (h.times (Cedar.vertical (Cedar.band (k*w) b i)))
        (frame k w a b (i+1) s) := by
  have hz : bump k 0 = 1 := by rw [Frond.bump_eq,pow_zero]
  simp only [frame,Block.plus,Block.promote,Block.times,Cedar.vertical,Cedar.band,hx,hy,
    add_zero,zero_add,max_self,Nat.sub_self,mul_zero,hz,one_mul,align_word (k*w) b i s h hl]
  simp only [merge,leaf]
  congr 1
  ring

theorem row_size (k a : ℕ) (d : Bool) (p : Poly) :
    (row k a d p).dx = a ∧ (row k a d p).dy = 0 := by
  cases d <;> exact ⟨rfl,rfl⟩

end
end VortexM2.Pine
