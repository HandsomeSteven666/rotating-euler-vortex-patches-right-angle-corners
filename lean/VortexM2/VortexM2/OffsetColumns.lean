import VortexM2.OffsetTrim
import VortexM2.OffsetBudget

open Set MeasureTheory Filter
namespace VortexM2.Offset
noncomputable section
open Sector Exchange
variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ} {F P C : ℝ → ℝ}

variable {I : Bracket}

/-- The cost of clipping, the omitted origin interval, and every rounded moment
fits in the original width. -/
theorem budgets :
    penalty 25600 165 (cut 2) (corner 2)+32*12615*(start 2)^2 ≤ allowance-fee 2 ∧
    penalty 22 1 (cut 3) (corner 3)+32*10*(start 3)^2 ≤ allowance-fee 3 := by
  norm_num [penalty,cut,corner,start,allowance,fee]

theorem symmetry (m : ℕ) (F P : ℝ → ℝ) (s t : ℝ) :
    t*remainder m F P s t+s*remainder m F P t s =
      2*t*changeWeight m F P s t*(baseLog m F s-baseLog m F t) := by
  unfold remainder changeWeight
  rw [logPair_symm F (cut m) t s]
  ring

def center2 (i : Dozen.Id) (s : ℝ) :=
  evaluate 2 Scalar.old (Dozen.ratio i) s (mass2 i) (packed i)
def center3 (s : ℝ) := evaluate 3 Solo.F Solo.ratio s mass3 bankThree

/-- The interval bounds may depend on s. This allows cancellations in s
between the fixed part and the integral of the remainder. -/
def Rest (m : ℕ) (F P C : ℝ → ℝ) (I : Bracket) (δ : ℝ) :=
  ∀ s ∈ Ioc δ Real.pi, ∃ a b,
    Table (fun t l k => remainder m F P s t ∈ Icc l k) (start m) Real.pi a b ∧
    I.lo s ≤ C s+a ∧ C s+b ≤ I.hi s

def Columns2 (I : Dozen.Id → Bracket) : Prop :=
  Samples2 ∧ ∀ i, Rest 2 Scalar.old (Dozen.ratio i) (center2 i) (I i) Prism.start2

def Columns3 (I : Bracket) : Prop :=
  Samples3 ∧ Rest 3 Solo.F Solo.ratio center3 I Prism.start3

theorem combine_bounds (hf : |x-y| ≤ ε) (hl : I.lo s ≤ y+a) (hu : y+b ≤ I.hi s)
    (he : z ∈ Icc (x+a-(allowance-ε)) (x+b+(allowance-ε))) :
    z ∈ Icc ((spread I).lo s) ((spread I).hi s) := by
  rw [abs_le] at hf
  change I.lo s-allowance ≤ z ∧ z ≤ I.hi s+allowance
  constructor <;> linarith only [he.1,he.2,hl,hu,hf.1,hf.2]

theorem Columns2.tail {I : Dozen.Id → Bracket} (h : Columns2 I) (i : Dozen.Id)
    (hs : s ∈ Ioc 0 Real.pi) (hd : Prism.start2 < s) :
    Dozen.q i s ∈ Icc ((spread (I i)).lo s) ((spread (I i)).hi s) := by
  obtain ⟨a,b,ht,hl,hu⟩ := h.2 i s ⟨hd,hs.2⟩
  have hr : start 2 ∈ Icc 0 (s/2) := by
    norm_num [Prism.start2,start] at hd ⊢
    linarith only [hd]
  have he := estimate Prism.two (clampedCandidate_continuous oldCoefficients)
    (Dozen.ratio_cont i) (fun _ ht => (ratio_cap i ht).1) (rate_two i) budgets.1 hs hr rfl ht
  rw [fixed_two] at he
  have hc : |fixed2 i s-center2 i s| ≤ fee 2 := by
    rw [center2,packed_eq]
    exact approx_two h.1.checked i hs
  exact combine_bounds hc hl hu he

theorem Columns3.tail (h : Columns3 I) (hs : s ∈ Ioc 0 Real.pi) (hd : Prism.start3 < s) :
    Solo.q s ∈ Icc ((spread I).lo s) ((spread I).hi s) := by
  obtain ⟨a,b,ht,hl,hu⟩ := h.2 s ⟨hd,hs.2⟩
  have hr : start 3 ∈ Icc 0 (s/2) := by
    norm_num [Prism.start3,start] at hd ⊢
    linarith only [hd]
  have he := estimate Prism.three Solo.profile_F.cont solo_cont
    (fun _ ht => Prism.solo_ratio ht) rate_three budgets.2 hs hr rfl ht
  rw [fixed_three] at he
  exact combine_bounds (approx_three h.1.checked hs) hl hu he

end
end VortexM2.Offset
