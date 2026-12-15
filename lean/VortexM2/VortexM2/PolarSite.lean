import VortexM2.PolarPlane

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}
variable {A X : ℤ}
open Bridge (R rp)
open Primitive (logAnti plane)
variable {q h w : ℝ} {P U Q H V : ℤ}
open LogFit (Block count input)
open PlaneFit (site)
variable {i : Fin 32} {j : ℕ} {c e : List ℕ} {b₀ : Block}

def width (b : Block) (k : ℕ) : ℕ := match b with
  | .middle => 2^(49+k)
  | .far => 2^(51+k)
  | _ => 2^k

def loc (b : Block) (k : ℕ) (i : Fin 32) : ℤ :=
  let y := width b k * (scale + Fine.xi i)
  match b with
  | .left => (grid:ℤ) - y
  | .right => (grid:ℤ) + y
  | _ => y

def sampleCode (c : List ℕ) (j : ℕ) (b : Block) (k : ℕ) (i : Fin 32) :=
  FastQ.run c (input j b k i)

def column (c e : List ℕ) (j : ℕ) (b : Block) (k : ℕ) (i : Fin 32) :=
  let n := sampleCode c j b k i
  let u := loc b k i
  kernel (grid * FastQ.midpoint e j) (u * FastQ.unit) (u * n) n

def piece (c e : List ℕ) (j : ℕ) (b : Block) (k : ℕ) (i : Fin 32) : ℤ :=
  ((Fine.wi i * width b k:ℕ):ℤ) * column c e j b k i

theorem width_real (b : Block) (k : ℕ) :
    (width b k:ℝ) = (2:ℝ)^48 * LogFit.step b k := by
  cases b <;> simp only [width,LogFit.step,LogFit.base,Window.node,Window.gap,
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,pow_add] <;> ring

theorem loc_real (b : Block) (k : ℕ) (i : Fin 32) :
    (loc b k i:ℝ) = grid * site b k i := by
  have he : ((width b k * (scale+Fine.xi i):ℕ):ℝ) =
      grid * (LogFit.step b k * (1+Fine.node i)) := by
    rw [Nat.cast_mul,width_real,Fine.node,grid]
    push_cast
    have hs := scale_pos
    field_simp
    ring
  cases b <;> simp only [loc,site,LogFit.atNode,LogFit.move,Int.cast_add,Int.cast_sub,
    Int.cast_natCast,he,mul_add,mul_sub,mul_one] at * <;> simp_all

end
end VortexM2.Polar
