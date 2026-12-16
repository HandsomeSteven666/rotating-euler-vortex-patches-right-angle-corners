import VortexM2.ExchangeRows

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

inductive Partition (R : ℝ → ℝ → Prop) : ℝ → ℝ → Prop where
  | leaf {a b : ℝ} (hab : a ≤ b) (h : R a b) : Partition R a b
  | join {a b x : ℝ} (hx : x ∈ Icc a b)
      (left : Partition R a x) (right : Partition R x b) : Partition R a b

theorem Partition.locate {R : ℝ → ℝ → Prop} (h : Partition R a b) (hs : s ∈ Ioc a b) :
    ∃ u v, s ∈ Ioc u v ∧ R u v := by
  induction h with
  | leaf _ he => exact ⟨_,_,hs,he⟩
  | @join a b x hx _ _ hl hr =>
    rcases le_or_gt s x with hh|hh
    · exact hl ⟨hs.1,hh⟩
    exact hr ⟨hh,hs.2⟩

theorem Table.weaken {R T : ℝ → ℝ → ℝ → Prop} (h : Table R a b u v)
    (e : ∀ x l k, R x l k → T x l k) : Table T a b u v := by
  induction h with
  | leaf hab hh => exact .leaf hab fun x hx => e _ _ _ (hh x hx)
  | join hx _ _ hl hr => exact .join hx hl hr

def Strip (m : ℕ) (F P : ℝ → ℝ) (I : Bracket) (a b : ℝ) : Prop :=
  ∃ r ∈ Ioc (0:ℝ) Real.pi, ∃ p ∈ Ioc (0:ℝ) Real.pi, ∃ z l h,
    (∀ s ∈ Ioc a b, Oscillation m F P s r z) ∧
    Table (fun t u v => ∀ s ∈ Ioc a b, kernel m F P r p s t ∈ Icc u v) 0 Real.pi l h ∧
    ∀ s ∈ Ioc a b, I.lo s ≤ l-(4*r*z+4*p*|s*P s|) ∧ h+(4*r*z+4*p*|s*P s|) ≤ I.hi s

def Stored (m : ℕ) (F P : ℝ → ℝ) (I : Bracket) := Partition (Strip m F P I) 0 Real.pi

theorem Stored.verified {I : Bracket} (h : Stored m F P I) : I.Verified m F P := by
  intro s hs
  obtain ⟨a,b,he,r,hr,p,hp,z,l,k,hz,ht,hv⟩ := Partition.locate h hs
  exact ⟨r,hr,p,hp,z,l,k,hz s he,ht.weaken (fun _ _ _ hr => hr s he),hv s he⟩

end
end VortexM2.Exchange
