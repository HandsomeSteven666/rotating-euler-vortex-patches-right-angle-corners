import VortexM2.BoundaryLogAnnular

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

open FarQuad (rule)

def region (R : ℝ) (T : ℂ) := ‖T-3/2‖ ≤ (R+1)/4

theorem in_region {T : ℂ} (hr : 2 ≤ R) (ht : T ∈ ringDomain R) :
    region R ((3+(T+T⁻¹)/2)/2) := by
  have hp : 0 < R := by linarith only [hr]
  obtain ⟨ha,hb⟩ := ring_iff.mp ht
  have hm : 0 < ‖T‖ := lt_of_lt_of_le (by positivity) ha
  have hu : ‖T‖ + ‖T‖⁻¹ ≤ R+1 := by
    rw [← one_div ‖T‖]
    rcases le_total 1 ‖T‖ with h|h
    · linarith only [hb,div_le_self zero_le_one h]
    have hi := one_div_le_one_div_of_le (by positivity) ha
    rw [one_div_one_div] at hi
    linarith only [hi,h]
  unfold region
  rw [show (3+(T+T⁻¹)/2)/2-3/2 = (T+T⁻¹)/4 by ring,norm_div,Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (norm_add_le _ _).trans (by rwa [norm_inv])

theorem in_real (hr : 2 ≤ R) (ht : t ∈ Icc (1:ℝ) 2) : region R t :=
  le_trans (FarQuad.real_circle ht) (by linarith only [hr])

end
end VortexM2.BoundaryLog
