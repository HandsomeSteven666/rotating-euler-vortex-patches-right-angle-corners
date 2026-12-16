import VortexM2.PrismPrice

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Sector Exchange
variable {I : Bracket} {q : ℝ → ℝ} {J : ℝ → Bracket} {M A : ℝ}

open Pivot (massTerm)

def Zone (m : ℕ) (F : ℝ → ℝ) (J : ℝ → Bracket) (δ z u v : ℝ) : Prop :=
  ∃ r ∈ Ioc (0:ℝ) 1, ∃ p ∈ Ioc (0:ℝ) 1, ∃ a b,
    Table (fun s l h => ∀ d ∈ Ioc u v, massTerm m F d (r*d) (p*d) s ∈ Icc l h)
      0 Real.pi a b ∧
    Prism.Price m F J δ u v r p (a-4*p) (budget r p z a) ∧
    Prism.Price m F J δ u v r p (b+4*r) (budget r p z a)

theorem Zone.full (h : Zone m F J δ z u v) (hδ : δ ∈ Icc 0 Real.pi)
    (hM : 0 ≤ M) (hp : δ*M = 1/128) :
    Exchange.Slab m F (fun d => capped δ M (J d)) z u v := by
  obtain ⟨r,hr,p,hp',a,b,ht,hl,hu⟩ := h
  exact ⟨r,hr,p,hp',a,b,ht,hl.full hδ hM hp,hu.full hδ hM hp⟩

end
end VortexM2.Prism
