import VortexM2.ExchangeInflate

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

variable {q : ℝ → ℝ} {I : Bracket}

def StableStrip (m : ℕ) (F q P : ℝ → ℝ) (I : Bracket) (a b : ℝ) : Prop :=
  ∃ l h, Table (fun t u v => ∀ s ∈ Ioc a b, stable m F q P s t ∈ Icc u v)
    0 Real.pi l h ∧ ∀ s ∈ Ioc a b, I.lo s ≤ l ∧ h ≤ I.hi s

def Stable (m : ℕ) (F q P : ℝ → ℝ) (I : Bracket) :=
  Partition (StableStrip m F q P I) 0 Real.pi

theorem Stable.holds (h : Stable m F q P I) (hm : 2 ≤ m) (hf : Ridge.Data F)
    (hq : ∀ s ∈ Ioc (0:ℝ) Real.pi, s*q s = F s)
    (hp : ∀ t ∈ Ioc (0:ℝ) Real.pi, |P t| ≤ 12615)
    (hc : Rate P u v) (hb : penalty u v (cut m) (corner m)+fee*Real.pi ≤ allowance) :
    (spread I).Holds (Margin.mixed m F P) := by
  intro s hs
  obtain ⟨a,b,hx,l,j,ht,hj⟩ := Partition.locate h hs
  have hv : Table (fun t l k => kernel m F P (cut m) (corner m) s t ∈ Icc l k)
      0 Real.pi (l-fee*(Real.pi-0)) (j+fee*(Real.pi-0)) := by
    apply ht.inflate fee
    intro t hy y z hh
    have he := abs_le.mp (stable_gap m hf hs (hq s hs) (hp t hy))
    have hz := hh s hx
    constructor <;> linarith only [he.1,he.2,hz.1,hz.2]
  have hg := hc.estimate hm hf hs (cut_mem m) (corner_mem m) hv
  change I.lo s-allowance ≤ Margin.mixed m F P s ∧ Margin.mixed m F P s ≤ I.hi s+allowance
  constructor <;> linarith only [(hj s hx).1,(hj s hx).2,hg.1,hg.2,hb]

theorem stable_two {i : Dozen.Id} (h : Stable 2 Scalar.old shape2 (Dozen.ratio i) I) :
    (spread I).Holds (Dozen.q i) :=
  h.holds le_rfl Ridge.data2 (fun _ hs => shape_two hs) (fun _ ht => (ratio_cap i ht).1)
    (rate_two i) budget_guard.1

theorem stable_three (h : Stable 3 Solo.F shape3 Solo.ratio I) :
    (spread I).Holds Solo.q :=
  h.holds (by decide) Ridge.data3 (fun _ hs => shape_three hs) (fun _ ht => solo_cap ht)
    rate_three budget_guard.2

end
end VortexM2.Exchange
