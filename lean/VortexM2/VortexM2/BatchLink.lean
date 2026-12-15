import VortexM2.LeafKernel
import VortexM2.BatchCore

open Set MeasureTheory Filter
namespace VortexM2.Batch
noncomputable section
open LogFit (Block)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {k n j : ℕ} {c e ds : List ℕ}

def transfer : Leaf.LogFit.Block → Block
  | .small => .small
  | .left => .left
  | .right => .right
  | .middle => .middle
  | .far => .far

variable {f : ℕ → ℕ → ℕ}

set_option exponentiation.threshold 2048

theorem locate (n s k : ℕ) : Leaf.Polar.locate n s k = Polar.locate n s k := by
  induction s generalizing k with
  | zero => rfl
  | succ s ih => simp only [Leaf.Polar.locate, Polar.locate, ih]

theorem log_eq (n : ℕ) : Leaf.Straight.logNat n = Straight.logNat n := by
  simp only [Leaf.Straight.logNat,locate,Straight.logNat]
  rfl

theorem atom_eq (a x : ℕ) : Leaf.Straight.atom a x = Straight.atom a x := by
  rw [Leaf.Straight.atom,log_eq]
  rfl

theorem signed_eq (a x : ℤ) : Leaf.Straight.signed a x = Straight.signed a x := by
  simp only [Leaf.Straight.signed,atom_eq,Straight.signed]

theorem tail_eq (x : ℕ) : Leaf.Straight.tail x = Straight.tail x := by
  rw [Leaf.Straight.tail,log_eq]
  rfl

theorem core_eq (p u h : ℤ) (q : ℕ) :
    Leaf.Straight.kernel p u h q = Straight.kernel p u h q := by
  simp only [Leaf.Straight.kernel,Leaf.Straight.line,signed_eq,tail_eq,
    Straight.kernel,Straight.line]
  rfl

theorem loc_eq (b : Leaf.LogFit.Block) (k : ℕ) (i : Fin 32) :
    Leaf.Polar.loc b k i = Polar.loc (transfer b) k i := by
  cases b <;> rfl

theorem width_eq (b : Leaf.LogFit.Block) (k : ℕ) :
    Leaf.Polar.width b k = Polar.width (transfer b) k := by
  cases b <;> rfl

theorem input_eq (j : ℕ) (b : Leaf.LogFit.Block) (k : ℕ) (i : Fin 32) :
    Leaf.LogFit.input j b k i = LogFit.input j (transfer b) k i := by
  cases b <;> rfl

theorem piece_eq (f : ℕ → ℕ → ℕ) (e : List ℕ) (j : ℕ)
    (b : Leaf.LogFit.Block) (k : ℕ) (i : Fin 32) :
    Leaf.Straight.piece f e j b k i = Straight.piece f e j (transfer b) k i := by
  simp only [Leaf.Straight.piece,core_eq,width_eq,loc_eq,input_eq,Straight.piece]
  rfl

theorem panel_eq (f : ℕ → ℕ → ℕ) (e : List ℕ) (j : ℕ)
    (b : Leaf.LogFit.Block) (k : ℕ) :
    ((List.finRange 32).map (fun i => Leaf.Straight.piece f e j b k i)).sum =
      ∑ i : Fin 32, Straight.piece f e j (transfer b) k i := by
  simp only [piece_eq]
  rw [← List.sum_toFinset _ (List.nodup_finRange 32)]
  congr 1

theorem tile_eq (f : ℕ → ℕ → ℕ) (e : List ℕ) (j t : ℕ) :
    Leaf.Straight.tile f e j t = Straight.tile f e j t := by
  simp only [Leaf.Straight.tile,panel_eq,transfer,Straight.tile]

theorem accepted (ht : Leaf.accepted f e j ds n) : Straight.passes f e j ds n := by
  unfold Leaf.accepted Leaf.Straight.triple at ht
  simp only [tile_eq] at ht
  have he : (((Straight.triple f e j n - Polar.digit ds n * Polar.stride).natAbs:ℕ):ℤ)
      ≤ ((2^1384:ℕ):ℤ) := Int.ofNat_le.mpr ht
  rw [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] at he
  exact he

theorem link {d : ℕ} (hf : ∀ x y, f x y = FastQ.fold x y c)
    (ht : Leaf.Prefix (Leaf.accepted f e j ds) 67)
    (hm : Polar.margin e j ds d) : Polar.Check c e j d :=
  combine hf (fun _ hn => accepted (ht _ hn)) hm

end
end VortexM2.Batch
