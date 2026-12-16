import VortexM2.ExchangeIntegral
import VortexM2.Stage38

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

structure Bracket where
  lo : ℝ → ℝ
  hi : ℝ → ℝ

def Bracket.Holds (I : Bracket) (C : ℝ → ℝ) : Prop :=
  ∀ s ∈ Ioc (0:ℝ) Real.pi, C s ∈ Icc (I.lo s) (I.hi s)

def Bracket.Verified (I : Bracket) (m : ℕ) (F P : ℝ → ℝ) : Prop :=
  ∀ s ∈ Ioc (0:ℝ) Real.pi, Enclosed m F P s (I.lo s) (I.hi s)

def blend (I : Dozen.Id → Bracket) (d : ℝ) : Bracket :=
  ⟨fun s => ∑ i, Dozen.hat i d*(I i).lo s, fun s => ∑ i, Dozen.hat i d*(I i).hi s⟩

def single (I : Bracket) (d : ℝ) : Bracket :=
  ⟨fun s => Solo.u d*I.lo s, fun s => Solo.u d*I.hi s⟩

theorem blend_holds {I : Dozen.Id → Bracket}
    (h : ∀ i, (I i).Verified 2 Scalar.old (Dozen.ratio i)) (d : ℝ) :
    (blend I d).Holds (Dozen.blend d) := by
  intro s hs
  have hv (i : Dozen.Id) : Dozen.q i s ∈ Icc ((I i).lo s) ((I i).hi s) :=
    (h i s hs).bound Ridge.data2 (Fold.size2 i).meas hs
  exact ⟨Finset.sum_le_sum (s:=Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (hv i).1 (Dozen.hat_pos i d),
    Finset.sum_le_sum (s:=Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (hv i).2 (Dozen.hat_pos i d)⟩

theorem single_holds {I : Bracket} (h : I.Verified 3 Solo.F Solo.ratio) (hd : 0 < d) :
    (single I d).Holds (Clip.single d) := by
  intro s hs
  have hv : Solo.q s ∈ Icc (I.lo s) (I.hi s) :=
    (h s hs).bound Ridge.data3 Fold.size3.meas hs
  have he : 0 ≤ Solo.u d := by unfold Solo.u;positivity
  exact ⟨mul_le_mul_of_nonneg_left hv.1 he,mul_le_mul_of_nonneg_left hv.2 he⟩

end
end VortexM2.Exchange
