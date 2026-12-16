import VortexM2.ExchangePartition

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open Pivot

def budget (r p z a : ℝ) := z*(a-4*p)-((1-z)+r)*(4*r)-4*p^2

def PriceOn (m : ℕ) (F : ℝ → ℝ) (J : ℝ → Bracket) (u v r p x z : ℝ) : Prop :=
  ∃ l h, Table (fun s lo hi => ∀ d ∈ Ioc u v,
    Load m F (J d) d (r*d) (p*d) x s lo hi) 0 Real.pi l h ∧ h ≤ z

def Slab (m : ℕ) (F : ℝ → ℝ) (J : ℝ → Bracket) (z u v : ℝ) : Prop :=
  ∃ r ∈ Ioc (0:ℝ) 1, ∃ p ∈ Ioc (0:ℝ) 1, ∃ a b,
    Table (fun s l h => ∀ d ∈ Ioc u v, massTerm m F d (r*d) (p*d) s ∈ Icc l h)
      0 Real.pi a b ∧
    PriceOn m F J u v r p (a-4*p) (budget r p z a) ∧
    PriceOn m F J u v r p (b+4*r) (budget r p z a)

variable {J : ℝ → Bracket}

theorem PriceOn.at_phase (ht : PriceOn m F J u v r p x z) (hd : d ∈ Ioc u v) :
    Price m F (J d) d (r*d) (p*d) x z := by
  obtain ⟨l,h,he,hb⟩ := ht
  exact ⟨l,h,he.weaken fun _ _ _ ht => ht d hd,hb⟩

theorem Slab.row (ht : Slab m F J z u v) (hd : d ∈ Ioc u v) (hh : d ∈ Ioc 0 Real.pi) :
    Row m F (J d) z d := by
  obtain ⟨r,hr,p,hp,a,b,hm,hl,hu⟩ := ht
  have hr' : r*d ∈ Ioc 0 d :=
    ⟨mul_pos hr.1 hh.1,mul_le_of_le_one_left hh.1.le hr.2⟩
  have hp' : p*d ∈ Ioc 0 Real.pi :=
    ⟨mul_pos hp.1 hh.1,(mul_le_of_le_one_left hh.1.le hp.2).trans hh.2⟩
  refine ⟨r*d,hr',p*d,hp',a,b,hm.weaken (fun _ _ _ ht => ht d hd),?_⟩
  simp only [room,mul_div_cancel_right₀ _ hh.1.ne']
  exact ⟨hl.at_phase hd,hu.at_phase hd⟩

end
end VortexM2.Exchange
