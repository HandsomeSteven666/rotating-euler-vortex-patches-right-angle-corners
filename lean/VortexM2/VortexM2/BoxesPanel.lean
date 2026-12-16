import VortexM2.BoxesGuard

namespace VortexM2.Boxes
noncomputable section
open MomentSum (block corrected den total passes check)
variable {m n k w i j q : ℕ} {a b c d x y : ℤ} {C D : ℕ → ℤ}

structure Position where
  base : ℕ
  width : ℕ
  count : ℕ
  factor : ℕ
  pos : ℕ

def entry (C : ℕ → ℤ) (p : Position) (l : Fin 32) :=
  (Fine.wi l:ℤ) * C (GlobalQ.place p.base p.width p.count p.pos l)

def portion (C : ℕ → ℤ) (p : Position) :=
  (p.factor:ℤ)*p.width * ∑ l : Fin 32, entry C p l

def chunk (C : ℕ → ℤ) (p : Position) (g : Fin 8) : ℤ :=
  (p.factor:ℤ)*p.width * ∑ l : Fin 4, entry C p (finProdFinEquiv (g,l))

def digit (u : ℕ) (g : Fin 8) : ℤ :=
  ((((u >>> (128*g.val)) % 2^128):ℕ):ℤ) - 2^127

def pieces (C D : ℕ → ℤ) (p : Position) (u v : ℕ) (g : Fin 8) : Prop :=
  Near 1 (chunk C p g) (digit u g) ∧ Near 1 (chunk D p g) (digit v g)

instance (C D : ℕ → ℤ) (p : Position) (u v : ℕ) (g : Fin 8) :
    Decidable (pieces C D p u v g) := by unfold pieces Near; infer_instance

theorem eight {f : Fin 8 → Prop}
    (h₀ : f 0) (h₁ : f 1) (h₂ : f 2) (h₃ : f 3)
    (h₄ : f 4) (h₅ : f 5) (h₆ : f 6) (h₇ : f 7) : ∀ g, f g := by
  intro g
  fin_cases g <;> assumption

theorem partition (C : ℕ → ℤ) (p : Position) :
    (∑ g : Fin 8, chunk C p g) = portion C p := by
  unfold chunk portion
  rw [← Finset.mul_sum,← Fintype.sum_prod_type
    (fun z : Fin 8 × Fin 4 => entry C p (finProdFinEquiv z))]
  exact congrArg _ ((finProdFinEquiv : Fin 8 × Fin 4 ≃ Fin 32).sum_comp (entry C p))

def Both (n : ℕ) (x y a b : ℤ) := Near n x a ∧ Near n y b
def panel (C D : ℕ → ℤ) (p : Position) (a b : ℤ) := Both 8 (portion C p) (portion D p) a b

theorem verified {p : Position} {u v : ℕ} (ht : ∀ g, pieces C D p u v g) :
    panel C D p (∑ g : Fin 8, digit u g) (∑ g : Fin 8, digit v g) := by
  have h₁ := Near.sum Finset.univ (chunk C p) (digit u) (fun i _ => (ht i).1)
  have h₂ := Near.sum Finset.univ (chunk D p) (digit v) (fun i _ => (ht i).2)
  simpa only [panel,Both,Finset.card_univ,Fintype.card_fin,mul_one,partition] using
    And.intro h₁ h₂

end
end VortexM2.Boxes
