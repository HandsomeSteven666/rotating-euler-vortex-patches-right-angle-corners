import VortexM2.AcerCubic

open Filter Set
namespace VortexM2.Acer
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Aspen (linear)
open BoundaryLog (Small ratio series piece)
open Lens (root)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}

theorem rest_bound (hu : ‖1-u‖ ≤ 1/4) (hr : ‖W‖ ≤ 1) :
    ‖rest W (1-u)‖ ≤ 2 := by
  unfold rest
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_ofNat,Complex.norm_ofNat]
  have h : ‖2-(1-u)‖ ≤ 3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_ofNat]
    linarith only [hu]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hr 2
  have h₂ := mul_le_mul h (pow_le_pow_left₀ (norm_nonneg _) hr 3) (by positivity) (by norm_num)
  linarith only [h₁,h₂]

theorem remainder (h : Small u C r) (hc : ‖C‖ = 1) (hu : ‖u‖ ≤ 1)
    (hr : r ∈ Icc (0:ℝ) 1) (hn : 1 ≤ ‖(r:ℂ)-C‖) (ha : ‖1-u‖ ≤ 1/4) :
    ‖piece u C r-series3 C (1-u) (C/((r:ℂ)-C))‖ ≤ 4*‖1-u‖^4 := by
  have hq : ‖ratio u C r‖ ≤ ‖1-u‖ := by
    rw [ratio,norm_div,norm_mul,hc,mul_one]
    exact div_le_self (norm_nonneg _) hn
  have hh : ‖C/((r:ℂ)-C)‖ ≤ 1 := by
    rw [norm_div,hc]
    exact div_le_self zero_le_one hn
  have hb : ‖(r:ℂ)^2-(u*C)^2‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,norm_pow,norm_mul,hc,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1]
    linarith only [pow_le_pow_left₀ hr.1 hr.2 2,pow_le_pow_left₀ (norm_nonneg _) hu 2]
  have ht := (log_tail (hq.trans ha)).trans (pow_le_pow_left₀ (norm_nonneg _) hq 4)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (series 2 u C r) _).trans ?_
  rw [BoundaryLog.remove h,identity h.ne,norm_mul,norm_mul,norm_mul,norm_pow,hc,one_pow,one_mul,norm_pow]
  exact (add_le_add (mul_le_mul hb ht (norm_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_left (rest_bound ha hh) (by positivity))).trans_eq (by ring)

end
end VortexM2.Acer
