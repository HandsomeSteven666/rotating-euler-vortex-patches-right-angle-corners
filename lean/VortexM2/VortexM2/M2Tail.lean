import VortexM2.PanelSound
import VortexM2.MellinAlgebra
import VortexM2.ActualResidualTraceBridge
import Mathlib.Data.Complex.ExponentialBounds

namespace VortexM2.M2Tail
open Set TracePanel
noncomputable section

def dStar : ℝ := Real.pi * Real.exp (-64)
def cutoff : ℝ := Real.exp (-30)
def wmax : ℝ := (65 - Real.log 2)⁻¹
def w (d : ℝ) : ℝ := (endpointWeight d - Real.log 2)⁻¹
def P : ℝ → ℝ := centerPolynomial newCoefficients

def euclidean (p u y : ℝ) : ℝ :=
  2 * Real.log (u^2 + y^2) - Real.log ((u-1)^2 + (y-p)^2) -
    Real.log ((u+1)^2 + (y-p)^2) - 4*p*y/(u^2+y^2)

def column (p u q : ℝ) : ℝ := ∫ y in (0:ℝ)..u*q, euclidean p u y

def mellinJ (z : ℝ) : ℝ :=
  let p := mellinQ P z
  ∫ v in (-30:ℝ)..30,
    let q := mellinQ P (z/(1-z*v))
    Real.exp v * column p (Real.exp v) q -
      if 0 ≤ v then (1-p^2)*mellinC q else 0

def mellinConst : ℝ :=
  let ell := 1 + Real.log (Real.pi/(2*cutoff))
  (∫ s in cutoff..Real.pi, Real.exp (-initialNewtonProfile s) *
      kernelU s (initialNewtonProfile s)) -
    Real.pi - ell - ∫ t in (0:ℝ)..ell⁻¹, mellinF0 P t

def model (z : ℝ) : ℝ :=
  let p := mellinQ P z
  angularMoment initialNewtonProfile / 2 +
    (2*P z - z*P z^2 + (1-p^2)*(mellinConst + ∫ t in (0:ℝ)..z, mellinF0 P t) +
      mellinJ z)/(4*Real.pi)

def scaled (t : ℝ) : ℝ := model ((t+1)/2*wmax)

def reductionError (d : ℝ) : ℝ :=
  20*cutoff + 20000*d + 200*(d/cutoff) + 1000*d*endpointWeight d +
    (20*Real.exp (-30))/(4*Real.pi)

/-- The explicit unnormalized Mellin reduction is a separate analytic task. -/
structure Estimates : Prop where
  physical : ∀ d ∈ Ioc 0 dStar, |initialNewtonTrace d/d^2 - model (w d)| ≤ reductionError d
  analytic : Extension MellinEllipse.unitAnnulus 1000000 scaled
  nodes : Targets ends scaled

theorem dStar_pos : 0 < dStar := by unfold dStar; positivity

theorem log_at_star : endpointWeight dStar = 65 := by
  rw [endpointWeight,dStar,← div_div,div_self Real.pi_pos.ne',one_div,Real.log_inv,Real.log_exp]
  norm_num

theorem weight_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    endpointWeight b ≤ endpointWeight a :=
  add_le_add_left (Real.log_le_log (div_pos Real.pi_pos (ha.trans_le hab))
    (div_le_div_of_nonneg_left Real.pi_pos.le ha hab)) _

theorem model_le (h : Estimates) {d : ℝ} (hd : d ∈ Ioc 0 dStar) :
    |model (w d)| ≤ 4/10^12 := by
  have hl : 65 ≤ endpointWeight d := log_at_star ▸ weight_anti hd.1 hd.2
  have hp : 0 < 65-Real.log 2 := by linarith [Real.log_two_lt_d9]
  have hm : 0 < wmax := inv_pos.mpr hp
  have hw : w d ≤ wmax := inv_anti₀ hp (sub_le_sub_right hl _)
  have hw₀ : 0 ≤ w d := inv_nonneg.mpr (by linarith)
  have h₀ := div_nonneg hw₀ hm.le
  have h₁ := (div_le_one hm).mpr hw
  have ht := endpoint_bound h.analytic h.nodes (x:=2*(w d/wmax)-1)
    ⟨by linarith,by linarith⟩
  have he : (2*(w d/wmax)-1+1)/2*wmax = w d := by field_simp; ring
  rwa [scaled,he] at ht

private theorem exp_small (n : ℕ) :
    Real.exp (-(n:ℝ)) ≤ ((2718/1000:ℝ)^n)⁻¹ := by
  rw [Real.exp_neg,show (n:ℝ) = n * (1:ℝ) from (mul_one _).symm,Real.exp_nat_mul]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num)
    (by linarith [Real.exp_one_gt_d9]) n)

theorem cutoff_le : cutoff ≤ 1/10^13 := by
  have h := exp_small 30
  norm_num at h
  unfold cutoff
  exact h.trans (by norm_num)

theorem star_le : dStar ≤ 1/10^27 := by
  have h := exp_small 64
  norm_num at h
  exact (mul_le_mul Real.pi_lt_d2.le h (Real.exp_pos _).le
    (by norm_num)).trans (by norm_num)

theorem ratio_le : dStar/cutoff ≤ 6/10^15 := by
  have h := exp_small 34
  norm_num at h
  rw [dStar,cutoff,mul_div_assoc,← Real.exp_sub,show (-64:ℝ)- -30 = -34 by norm_num]
  exact (mul_le_mul Real.pi_lt_d2.le h (Real.exp_pos _).le
    (by norm_num)).trans (by norm_num)

theorem tail_le (h : Estimates) {d : ℝ} (hd : d ∈ Ioc 0 dStar) :
    |initialNewtonTrace d / (d^2 * endpointWeight d)| ≤ residualCap := by
  have hL : 65 ≤ endpointWeight d := log_at_star ▸ weight_anti hd.1 hd.2
  have hp : 0 < endpointWeight d := by linarith
  have hs := hd.2.trans star_le
  have hr := (div_le_div_of_nonneg_right hd.2
    (by unfold cutoff; positivity : 0 ≤ cutoff)).trans ratio_le
  have he : (20*Real.exp (-30))/(4*Real.pi) ≤ 2/10^13 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<4*Real.pi)).mpr
    have hc := cutoff_le
    unfold cutoff at hc
    linarith [Real.pi_gt_three]
  have ht := (abs_add_le _ _).trans (add_le_add (h.physical d hd) (model_le h hd))
  rw [sub_add_cancel] at ht
  rw [← div_div,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  apply ht.trans
  unfold reductionError residualCap
  have hprod := mul_le_mul_of_nonneg_right hs hp.le
  linarith only [hprod,hL,cutoff_le,hr,he,hs]

#print axioms model_le
#print axioms tail_le
end
end VortexM2.M2Tail
