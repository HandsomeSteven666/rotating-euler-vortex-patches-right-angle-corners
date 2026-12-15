import VortexM2.DiskRatio
import VortexM2.Gauss32CenteredError

open Set MeasureTheory Filter
namespace VortexM2.Disk
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {G P : ℝ → ℝ} {Y M : ℝ} {A H : Poly} {X Z V T : ℂ}

theorem of_real (hz : z ∈ Icc (0:ℝ) (1/127)) : parameter z := by
  change ‖254*(z:ℂ)-1‖ ≤ 5/4
  rw [show 254*(z:ℂ)-1 = ((254*z-1:ℝ):ℂ) by push_cast;rfl,
    Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [hz.1,hz.2]

def chart (T : ℂ) := panelJoukowski (1/254) (1/254) T

theorem radii (hT : T ∈ unitAnnulus) : 1/2 ≤ ‖T‖ ∧ ‖T‖ ≤ 2 :=
  ⟨by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hT.2,
    by simpa only [Metric.mem_closedBall,dist_zero_right] using hT.1⟩

theorem ellipse (hT : T ∈ unitAnnulus) : parameter (chart T) := by
  obtain ⟨ha,hb⟩ := radii hT
  have he : dist (chart T) (((1:ℝ)/254:ℝ):ℂ) ≤ 5/4*(1/254) :=
    panelJoukowski_distance_exact_scale (by norm_num) ha hb
  rw [dist_eq_norm] at he
  unfold parameter
  rw [show 254*chart T-1 = 254*(chart T-(((1:ℝ)/254:ℝ):ℂ)) by push_cast; ring,
    norm_mul,Complex.norm_ofNat]
  linarith only [he]

theorem chart_holo (hT : T ∈ unitAnnulus) : AnalyticAt ℂ chart T :=
  panelJoukowski_analyticAt (norm_pos_iff.mp
    ((by norm_num : (0:ℝ)<1/2).trans_le (radii hT).1))

theorem real_ratio (ht : audit A = true) (hu : u ∈ span) (hn : u ≠ 1)
    (hz : z ∈ Flat.chart) :
    let P := centerPolynomial (Density.decode A)
    |(u*Flat.profile P z u - mellinQ P z)/(u-1) - 1| ≤ 1/25 := by
  have he := ratio_bound ht hu hn (of_real (Ioc_subset_Icc_self hz))
  rw [ratio,sample_real,q_real] at he
  dsimp only
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  exact he

end
end VortexM2.Disk
