import VortexM2.BoundaryLogOuterPole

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


def analyticMode (A : Wall.Poly) (m k : ℕ) (h : ℝ) (j : ℕ) (Z : ℂ) :=
  turn m k Z 0 ^ 2 * fraction (width m h) (turn m k Z (-Atlas.graph A Z)) ^ j

theorem analyticMode_real (hg : Bridge.Frame (Hol.source A) F M) (hs : s ∈ Ioc 0 Real.pi)
    (m k : ℕ) (h : ℝ) (j : ℕ) :
    analyticMode A m k h j s = mode (width m h) (polarUnit (Orbit.angle m k s)) (rad m (F s)) j := by
  have he : turn m k s 0 = polarUnit (Orbit.angle m k s) := by
    simpa only [Complex.ofReal_zero,Orbit.center_eq] using turn_real m k s 0
  rw [analyticMode,Atlas.graph_real hg hs,he,pole_turn,mode]

theorem analyticMode_bound (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hz : Atlas.Region s Z) (hm : 2 ≤ m) (hh : 0 < h) (hl : h ≤ s) (hj : j ≤ 30) (k : ℕ) :
    AnalyticAt ℂ (analyticMode A m k h j) Z ∧
    ‖analyticMode A m k h j Z‖ ≤ 27^2*2^30 := by
  obtain ⟨hn,hb⟩ := fraction_bound (by omega : 1 ≤ m) hh (phase_safe ht hg hz hh hl) k
  have hf : AnalyticAt ℂ (fun W => turn m k W 0) Z := turn_holo analyticAt_id analyticAt_const _ _
  have he : AnalyticAt ℂ (fun W => turn m k W (-Atlas.graph A W)) Z :=
    turn_holo analyticAt_id (Atlas.graph_holo A hz).neg _ _
  have hc : AnalyticAt ℂ (fun W => fraction (width m h) (turn m k W (-Atlas.graph A W))) Z :=
    (analyticAt_const.mul he).div (analyticAt_const.sub he) hn
  refine ⟨(hf.pow 2).mul (hc.pow _),?_⟩
  have hx := (Complex.abs_im_le_norm _).trans hz.close
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero,abs_le] at hx
  have hu := turn_size hm k (show -6 ≤ Z.im+(0:ℂ).re by
    rw [Complex.zero_re];linarith only [hz.phase.2,Real.pi_lt_four,hx.1])
  rw [analyticMode,norm_mul,norm_pow,norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    ((pow_le_pow_left₀ (norm_nonneg _) hb j).trans (pow_le_pow_right₀ (by norm_num) hj))
    (by positivity) (by norm_num)

end
end VortexM2.BoundaryLog
