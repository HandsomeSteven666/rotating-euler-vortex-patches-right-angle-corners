import VortexM2.StraightVerifier

open Set MeasureTheory Filter
namespace VortexM2.Batch
noncomputable section
open LogFit (Block)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {k n j : ℕ} {c e ds : List ℕ}

def Prefix (p : ℕ → Prop) (n : ℕ) : Prop := ∀ t < n, p t

theorem nil (p : ℕ → Prop) : Prefix p 0 := by
  intro t h
  omega

theorem extend {p : ℕ → Prop} {n : ℕ} (hp : Prefix p n) (he : p n) :
    Prefix p (n+1) := by
  intro t ht
  by_cases hh : t = n
  · rwa [hh]
  exact hp _ (by omega)

theorem combine {d : ℕ} {f : ℕ → ℕ → ℕ} (hf : ∀ x y, f x y = FastQ.fold x y c)
    (ht : Prefix (Straight.passes f e j ds) 67)
    (hm : Polar.margin e j ds d) : Polar.Check c e j d := by
  refine Polar.verified (ds:=ds) ?_ hm
  intro t
  exact Straight.sound hf (ht t.val t.isLt)

end
end VortexM2.Batch
