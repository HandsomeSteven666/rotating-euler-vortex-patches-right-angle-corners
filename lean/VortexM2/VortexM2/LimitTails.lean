import VortexM2.LimitIntegral

open Set MeasureTheory Filter
namespace VortexM2.Limit
noncomputable section
open Sector Axis
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem small2 (hd : d ∈ Ioc 0 Real.pi) (hl : 10^16 ≤ endpointWeight d) :
    |Low.traceF 2 initialNewtonProfile d| ≤ residualCap := by
  have g : GoodPhaseProfile initialNewtonProfile (5*Real.pi) :=
    newCenter_goodProfile 0 (by simp [radius])
  have hc : Cap initialNewtonProfile (5*Real.pi) 5 :=
    fun s hs => ⟨g.nonneg s hs,g.cap s hs,g.cone s hs⟩
  have hx : Zone d := ⟨hd,by linarith only [hl]⟩
  refine (normalized (by decide) g.continuous.measurable hc (ray2 hx)).trans ?_
  rw [div_le_iff₀ hx.pos,residualCap]
  linarith only [hl]

theorem small3 (hd : d ∈ Ioc 0 Real.pi) (hl : 10^13 ≤ endpointWeight d) :
    |Low.traceF 3 Solo.F d| ≤ 24/100000000000 := by
  have hx : Zone d := ⟨hd,by linarith only [hl]⟩
  refine (normalized (by decide) Solo.profile_F.cont.measurable Solo.cap_F (ray3 hx)).trans ?_
  rw [div_le_iff₀ hx.pos]
  linarith only [hl]

theorem dyadic (n : ℕ) (hx : x ∈ Icc 1 ((2:ℝ)^n)) (hn : 0 < n) :
    ∃ i : Fin n, ∃ u ∈ Icc (1:ℝ) 2, x = 2^i.val * u := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : 2^n ≤ x
    · refine ⟨⟨n,by omega⟩,x/2^n,⟨(one_le_div (by positivity)).mpr he,?_⟩,
        (mul_div_cancel₀ x (by positivity : (2:ℝ)^n ≠ 0)).symm⟩
      rw [div_le_iff₀ (by positivity),← pow_succ']
      exact hx.2
    have hn' : 0 < n := Nat.pos_of_ne_zero (by
      rintro rfl
      exact he (by simpa using hx.1))
    obtain ⟨i,u,hu,h⟩ := ih ⟨hx.1,(lt_of_not_ge he).le⟩ hn'
    exact ⟨i.castSucc,u,hu,h⟩

def angle (x : ℝ) := Real.pi * Real.exp (1-x)

theorem angle_phase (hx : 1 ≤ x) : angle x ∈ Ioc 0 Real.pi :=
  ⟨by unfold angle; positivity,
    mul_le_of_le_one_right Real.pi_pos.le (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hx))⟩

theorem at_weight (hd : 0 < d) : angle (endpointWeight d) = d := by
  rw [angle,endpointWeight,show 1-(1+Real.log (Real.pi/d)) = -Real.log (Real.pi/d) by ring,
    Real.exp_neg,Real.exp_log (by positivity),inv_div,mul_div_cancel₀ _ Real.pi_pos.ne']

end
end VortexM2.Limit
