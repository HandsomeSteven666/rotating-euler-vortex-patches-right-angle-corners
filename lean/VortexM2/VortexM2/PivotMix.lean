import VortexM2.PivotCheck
import VortexM2.FoldFactors

open Set MeasureTheory Filter
namespace VortexM2.Pivot
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

def approx (m : ℕ) (F P : ℝ → ℝ) (δ s : ℝ) :=
  P s * s^2 * area m F s (Fold.width δ s) (Fold.width δ s) -
    ∫ t, P t * t^2 * rowTerm m F t (Fold.width δ t) (Fold.width δ t) s ∂phaseMeasure

def mix2 (d s : ℝ) := ∑ i : Dozen.Id,
  Dozen.hat i d * approx 2 Scalar.old (Dozen.ratio i) (1/20000) s
def mix3 (d s : ℝ) := Solo.u d * approx 3 Solo.F Solo.ratio (1/2000) s

theorem approx_eq {δ : ℝ} (hm : m = 2 ∨ m = 3) (F P : ℝ → ℝ)
    (hδ : 0 < δ) (hs : s ∈ Ioc 0 Real.pi) :
    Fold.approx m F P δ s = approx m F P δ s := by
  have h := Fold.width_mem hδ hs.1
  rw [Fold.approx,approx,area_eq hm F hs h h.1]
  congr 1
  · ring
  apply integral_congr_ae
  filter_upwards [regular_ae s] with t ht
  have ha := Fold.width_mem hδ ht.1.1
  have hb : Regular t s := ⟨hs,ht.2.1.symm,fun he => ht.2.2 (by linarith only [he])⟩
  rw [(rows hm F ht.1 ha ha.1 hb).2,mul_assoc]

theorem mix2_eq (d : ℝ) : Fold.mix2 d =ᵐ[phaseMeasure] mix2 d := by
  filter_upwards [regular_ae 0] with s hs
  unfold Fold.mix2 mix2
  exact Finset.sum_congr rfl fun i _ => congrArg (Dozen.hat i d * ·)
    (approx_eq (Or.inl rfl) Scalar.old (Dozen.ratio i) (by norm_num : (0:ℝ) < 1/20000) hs.1)

theorem mix3_eq (d : ℝ) : Fold.mix3 d =ᵐ[phaseMeasure] mix3 d := by
  filter_upwards [regular_ae 0] with s hs
  exact congrArg (Solo.u d * ·)
    (approx_eq (Or.inr rfl) Solo.F Solo.ratio (by norm_num : (0:ℝ) < 1/2000) hs.1)

end
end VortexM2.Pivot
