import VortexM2.CotinusIdentity

open Filter Set
namespace VortexM2.Cotinus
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

open BoundaryLog (Small ratio series piece)
open Ulmus (amplitude powerSum)
open Acer (quotient moment)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}

theorem log_tail (hz : ‖z‖ ≤ 1/4) :
    ‖Complex.log (1+z)-Complex.logTaylor 18 z‖ ≤ ‖z‖^18 := by
  have he := Complex.norm_log_sub_logTaylor_le 17 (z:=z) (by linarith only [hz])
  refine he.trans ?_
  have hn : 0 < 1-‖z‖ := by linarith only [hz]
  have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2)
    (show 1/2 ≤ 1-‖z‖ by linarith only [hz])
  rw [one_div] at hu
  norm_num at hu
  rw [div_le_iff₀ (by positivity)]
  simpa using mul_le_mul_of_nonneg_left (hu.trans (show (2:ℝ) ≤ 17+1 by norm_num))
    (pow_nonneg (norm_nonneg z) 18)


theorem rest_bound (hc : ‖C‖ = 1) (ha : ‖1-u‖ ≤ 1/20) (hr : ‖W‖ ≤ 5/4) :
    ‖residue 15 (1-u) (fun n => C^2*W^n)‖ ≤ 20 := by
  have h : ‖2-(1-u)‖ ≤ 3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_ofNat]
    linarith only [ha]
  unfold residue
  refine (norm_add_le _ _).trans ?_
  simp only [norm_div,norm_mul,norm_pow,hc,one_pow,one_mul,Complex.norm_natCast]
  norm_num
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hr 16
  have h₂ := mul_le_mul h (pow_le_pow_left₀ (norm_nonneg _) hr 17) (by positivity) (by norm_num)
  linarith only [h₁,h₂]

theorem rem_bound (hc : ‖C‖ = 1) (hl : C.re ≤ 1/2) (hu : ‖u‖ ≤ 1)
    (hr : r ∈ Icc (0:ℝ) 1) (he : e ∈ Ioc (0:ℝ) (1/60))
    (ht : ‖1-u‖ ≤ 3*e) (hg : 1-u = (e:ℂ)*T) :
    ‖piece u C r-(e:ℂ)*term e T (fun n => C^2*(C/((r:ℂ)-C))^n)‖ ≤ e*(1/10^19) := by
  obtain ⟨h,hq,hbq⟩ := fraction hc hl hr.1 he ht
  have ha : ‖1-u‖ ≤ 1/20 := by linarith only [ht,he.2]
  have hh : ‖C/((r:ℂ)-C)‖ ≤ 5/4 := by
    have hl' := separated hc hl hr.1
    rw [norm_div,hc,div_le_iff₀ (by linarith only [hl'])]
    linarith only [hl']
  have hb : ‖(r:ℂ)^2-(u*C)^2‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,norm_pow,norm_mul,hc,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1]
    linarith only [pow_le_pow_left₀ hr.1 hr.2 2,pow_le_pow_left₀ (norm_nonneg _) hu 2]

  have hlog := log_tail (z:=ratio u C r) (by linarith only [hbq])
  refine (norm_sub_le_norm_sub_add_norm_sub _ (series 16 u C r) _).trans ?_
  rw [BoundaryLog.remove h,identity h.ne hg,norm_mul,norm_mul,norm_pow,norm_neg]
  refine (add_le_add (mul_le_mul hb hlog (norm_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_left (rest_bound hc ha hh) (by positivity))).trans ?_
  rw [pow_succ _ 17,pow_succ _ 17]
  have h₁ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbq 17) hq (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha 17) ht (norm_nonneg _) (by positivity)
  linarith only [h₁,h₂,he.1]

end
end VortexM2.Cotinus
