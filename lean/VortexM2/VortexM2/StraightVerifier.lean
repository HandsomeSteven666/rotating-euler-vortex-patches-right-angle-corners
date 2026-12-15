import VortexM2.StraightKernel
import VortexM2.PolarVerified

open Set MeasureTheory Filter
namespace VortexM2.Straight
noncomputable section
open LogFit (Block)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {k n j : ℕ} {i : Fin 32} {b₀ : Block}

variable {f : ℕ → ℕ → ℕ} {c e ds : List ℕ}

def tile (f : ℕ → ℕ → ℕ) (e : List ℕ) (j r : ℕ) : ℤ :=
  let panel := fun b k => ∑ i : Fin 32, piece f e j b k i
  if r < 47 then panel .small r else
  if r < 94 then panel .left (r-47) else
  if r < 142 then panel .right (r-94) else
  if r < 144 then panel .middle (r-142) else
  panel .far (r-144)

def triple (f : ℕ → ℕ → ℕ) (e : List ℕ) (j t : ℕ) : ℤ :=
  tile f e j (3*t) + tile f e j (3*t+1) + tile f e j (3*t+2)

def passes (f : ℕ → ℕ → ℕ) (e : List ℕ) (j : ℕ) (ds : List ℕ) (t : ℕ) : Prop :=
  |triple f e j t - Polar.digit ds t * Polar.stride| ≤ Polar.stride

instance (f : ℕ → ℕ → ℕ) (e : List ℕ) (j : ℕ) (ds : List ℕ) (t : ℕ) :
    Decidable (passes f e j ds t) := by unfold passes; infer_instance

theorem tile_eq (hf : ∀ x y, f x y = FastQ.fold x y c) (e : List ℕ) (j t : ℕ) :
    tile f e j t = Polar.tile c e j t := by
  simp only [tile,piece_eq hf,Polar.tile,Polar.panel]

theorem sound (hf : ∀ x y, f x y = FastQ.fold x y c)
    (h : passes f e j ds n) : Polar.matchesAt c e j ds n := by
  simpa only [passes,triple,tile_eq hf,Polar.matchesAt,Polar.triple] using h

end
end VortexM2.Straight
