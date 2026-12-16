import VortexM2.BoundaryLogGridSum

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

open Metric
variable {H : ℂ → ℂ}

def ringDomain (R : ℝ) := closedBall (0:ℂ) R \ ball 0 (1/R)

theorem ring_iff {Z : ℂ} : Z ∈ ringDomain R ↔ 1/R ≤ ‖Z‖ ∧ ‖Z‖ ≤ R := by
  simp only [ringDomain,mem_diff,mem_closedBall,mem_ball,dist_zero_right,not_lt,and_comm]

theorem ring_subset (hr : 2 ≤ R) : unitAnnulus ⊆ ringDomain R := by
  intro Z hZ
  obtain ⟨hl,hu⟩ := Disk.radii hZ
  exact ring_iff.mpr ⟨(one_div_le_one_div_of_le (by norm_num) hr).trans hl,hu.trans hr⟩

theorem coeff_ring (hr : 2 ≤ R) (hh : AnalyticOnNhd ℂ (joukowskiPull H) (ringDomain R))
    (hb : ∀ Z ∈ ringDomain R, ‖joukowskiPull H Z‖ ≤ b) (n : ℕ) :
    |chebRealCoeff H n| ≤ b*(1/R)^n := by
  have hp : 0 < R := by linarith only [hr]
  have hu : 1/R ≤ 1 := (div_le_self zero_le_one (by linarith only [hr]))
  have ho : AnalyticOnNhd ℂ (joukowskiPull H) (closedBall 0 R \ ball 0 1) :=
    fun z hz => hh z ⟨hz.1,fun h => hz.2 (ball_subset_ball hu h)⟩
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← annularCoeff_radius_eq (by norm_num : (0:ℝ)<1) (by linarith only [hr]) ho]
  have h := annularCoeff_norm_bound (H:=joukowskiPull H) (M:=b) hp
    (fun z hz => by
      have hz' : ‖z‖=R := by simpa only [mem_sphere,dist_zero_right] using hz
      exact hb z (ring_iff.mpr ⟨by linarith only [hz',hu,hr],hz'.le⟩)) (n:ℤ)
  simpa [zpow_neg,zpow_natCast,one_div,inv_pow] using h

end
end VortexM2.BoundaryLog
