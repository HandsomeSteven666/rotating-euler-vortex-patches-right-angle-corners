import VortexM2.LogFitFetch
import VortexM2.NearQuadTrace

open Set MeasureTheory Filter
namespace VortexM2.LogFit
noncomputable section
open Finset
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i : Fin 32} {k n a' b' : ℕ}
open Fine (scale scale_pos)

open Window (gap node)
open FarQuad (quadrature scaled rule)

inductive Block | small | left | right | middle | far

open Block

def count : Block → ℕ
  | small | left => 47
  | right => 48
  | middle => 2
  | far => 57

def base : Block → ℝ
  | small | left | right => gap
  | middle => 2
  | far => 8

def move (c : Block) (x : ℝ) : ℝ := match c with
  | left => 1-x
  | right => 1+x
  | _ => x

def step (c : Block) (k : ℕ) := node (base c) k
def point (c : Block) (k : ℕ) (i : Fin 32) := move c (step c k * (1+gauss32Node i))

def logCode (c : Block) (k : ℕ) (i : Fin 32) : ℤ := match c with
  | small => powerLog ((k:ℤ)-48) i
  | left => -(read (47+(48-k)) i : ℤ)
  | right => read (48-k) i
  | middle => powerLog ((k:ℤ)+1) i
  | far => powerLog ((k:ℤ)+3) i

def area (f : Block → ℕ → Fin 32 → ℝ) (c : Block) :=
  ∑ k ∈ Finset.range (count c), ∑ i : Fin 32, f c k i

def total (f : Block → ℕ → Fin 32 → ℝ) :=
  (area f small + area f left) + (area f right + area f middle) + area f far

def term (F : ℝ → ℝ) (c : Block) (k : ℕ) (i : Fin 32) :=
  gauss32Weight i * (step c k * F (point c k i))

theorem local_eq (F : ℝ → ℝ) : NearQuad.localSum F = total (term F) := by
  rfl

theorem down (k : ℕ) : node gap k = (2:ℝ)^((k:ℤ)-48) := by
  rw [node, zpow_sub₀ (by norm_num), zpow_natCast]
  norm_num [gap]
  ring

theorem slide (hk : k ≤ 48) (x : ℝ) :
    node gap k * (1+x) = offset x (48-k) := by
  rw [down k, show (k:ℤ) - 48 = -((48-k:ℕ):ℤ) by omega, zpow_neg, zpow_natCast,
    offset, div_eq_inv_mul]

end
end VortexM2.LogFit
