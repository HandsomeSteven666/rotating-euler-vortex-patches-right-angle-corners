import VortexM2.ExchangeBias

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

def StripBound (m : ℕ) (F P : ℝ → ℝ) (I : Bracket) (a b : ℝ) : Prop :=
  ∃ l h, Table (fun t u v => ∀ s ∈ Ioc a b,
    P s * front m F (cut m) (corner m) s t + P t * back m F (cut m) s t ∈ Icc u v)
    0 Real.pi l h ∧ ∀ s ∈ Ioc a b, I.lo s ≤ l ∧ h ≤ I.hi s

def Smooth (m : ℕ) (F P : ℝ → ℝ) (I : Bracket) :=
  Partition (StripBound m F P I) 0 Real.pi

def spread (I : Bracket) : Bracket :=
  ⟨fun s => I.lo s - allowance,fun s => I.hi s + allowance⟩

variable {I : Bracket}

theorem Smooth.holds (h : Smooth m F P I) (hf : Measurable F) (hp : Measurable P) :
    I.Holds (profile m F P) := by
  intro s hs
  obtain ⟨a,b,he,l,k,ht,hh⟩ := Partition.locate h hs
  have hw := ht.integral (kernel_meas m hf hp s (cut m) (corner m)).aestronglyMeasurable
    (Eventually.of_forall fun t _ _ hx => by rw [kernel_pair];exact hx s he)
  exact ⟨(hh s he).1.trans hw.2.1,hw.2.2.trans (hh s he).2⟩

theorem spread_holds (h : I.Holds C)
    (he : ∀ s ∈ Ioc (0:ℝ) Real.pi, |D s-C s| ≤ allowance) :
    (spread I).Holds D := by
  intro s hs
  obtain ⟨hl,hu⟩ := h s hs
  obtain ⟨hh,hv⟩ := abs_le.mp (he s hs)
  change I.lo s-allowance ≤ D s ∧ D s ≤ I.hi s+allowance
  constructor <;> linarith only [hl,hu,hh,hv]

theorem smooth_two {i : Dozen.Id} (h : Smooth 2 Scalar.old (Dozen.ratio i) I) :
    (spread I).Holds (Dozen.q i) :=
  spread_holds (h.holds Ridge.data2.meas (Fold.size2 i).meas) (fun _ hs => bias_two i hs)

theorem smooth_three (h : Smooth 3 Solo.F Solo.ratio I) :
    (spread I).Holds Solo.q :=
  spread_holds (h.holds Ridge.data3.meas Fold.size3.meas) (fun _ hs => bias_three hs)

end
end VortexM2.Exchange
