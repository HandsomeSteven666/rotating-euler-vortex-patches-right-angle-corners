import VortexM2.BoundaryLogTurnLog
import Mathlib.Analysis.Complex.Schwarz

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {A : Wall.Poly} {Z X Y : ℂ} {M : ℝ} {f g₁ : ℂ → ℂ}


open Metric

def aperture (s : ℝ) := if s ≤ 1/8 then (16:ℝ) else 128

theorem aperture_range (s : ℝ) : aperture s ∈ Icc (16:ℝ) 128 := by
  unfold aperture
  split <;> constructor <;> norm_num

theorem local_region (hs : s ∈ Ioc 0 Real.pi) (hz : ‖Z-s‖ ≤ s/aperture s) :
    Atlas.Region s Z := by
  have hp : (0:ℝ) < 16 := by norm_num
  refine ⟨hs,hz.trans (div_le_div_of_nonneg_left hs.1.le hp (aperture_range s).1),?_⟩
  rcases le_or_gt s (1/8) with h|h
  · exact Or.inl h
  rw [aperture,if_neg (not_le.mpr h)] at hz
  exact Or.inr hz

theorem graph_lip (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hs : s ∈ Ioc 0 Real.pi) (hz : ‖Z-s‖ < s/aperture s) :
    ‖Atlas.graph A Z - F s‖ ≤ aperture s/5*‖Z-s‖ := by
  have hc (W : ℂ) (h : W ∈ ball (s:ℂ) (s/aperture s)) : Atlas.Region s W := by
    rw [mem_ball,dist_eq_norm] at h
    exact local_region hs h.le
  have hd : DifferentiableOn ℂ (Atlas.graph A) (ball (s:ℂ) (s/aperture s)) :=
    fun W h => (Atlas.graph_holo A (hc W h)).differentiableAt.differentiableWithinAt
  have hb : MapsTo (Atlas.graph A) (ball (s:ℂ) (s/aperture s))
      (ball (Atlas.graph A s) (s/5)) := by
    intro W hw
    rw [mem_ball,dist_eq_norm,Atlas.graph_real hg hs]
    exact (Atlas.graph_close ht hg (hc W hw)).trans_lt (by linarith only [hs.1])
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hb
    (show Z ∈ ball (s:ℂ) (s/aperture s) by rwa [mem_ball,dist_eq_norm])
  have hp := hs.1
  have ha : 0 < aperture s := by linarith only [(aperture_range s).1]
  rwa [dist_eq_norm,dist_eq_norm,Atlas.graph_real hg hs,
    show s/5/(s/aperture s) = aperture s/5 by field_simp;ring] at he

end
end VortexM2.BoundaryLog
