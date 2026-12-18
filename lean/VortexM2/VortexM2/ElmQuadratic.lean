import VortexM2.ElmArc

open Filter Set
namespace VortexM2.Elm
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog (Small ratio series piece piece_error)

theorem lead_bound {c : ℂ} (hc : ‖c‖ = 1) (hu : ‖u‖ ≤ 1) (hn : 1 ≤ ‖(r:ℂ)-c‖) :
    ‖series 0 u c r‖ ≤ 2*‖1-u‖^2 := by
  have hf (x : ℂ) : Complex.logTaylor 2 x = x := by
    norm_num [Complex.logTaylor,Finset.sum_range_succ]
  have he : ‖ratio u c r‖ ≤ ‖1-u‖ := by
    rw [ratio,norm_div,norm_mul,hc,mul_one]
    exact div_le_self (norm_nonneg _) hn
  have hb : ‖1+u‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one];linarith only [hu])
  have ht : ‖1-u^2‖ ≤ 2*‖1-u‖ := by
    rw [show (1:ℂ)-u^2=(1+u)*(1-u) by ring,norm_mul]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  simp only [series,zero_add,hf,sub_self,mul_zero,zero_add,norm_mul,norm_pow,hc,one_pow,mul_one]
  exact (mul_le_mul ht he (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem quadratic {c : ℂ} (h : Small u c r) (hc : ‖c‖ = 1)
    (hu : ‖u‖ ≤ 1) (hr : r ∈ Icc (0:ℝ) 1) (hn : 1 ≤ ‖(r:ℂ)-c‖) :
    ‖piece u c r‖ ≤ 5*‖1-u‖^2 := by
  have he := piece_error h hc hu hr 0
  rw [pow_zero,mul_one] at he
  have ht := he.trans (div_le_self (by positivity) hn)
  have hh := norm_le_norm_add_norm_sub' (piece u c r) (series 0 u c r)
  linarith only [hh,ht,lead_bound hc hu hn]

theorem price {c : ℂ} (hc : ‖c‖ = 1) (hl : c.re ≤ 0)
    (hu : ‖u‖ ≤ 1) (hr : r ∈ Icc (0:ℝ) 1) (he : e ∈ Ioc (0:ℝ) (1/12))
    (ht : ‖1-u‖ ≤ 3*e) :
    ‖Clover.core e u c r‖ ≤ 45*e := by
  have hn := separated hc hl hr.1
  have h : Small u c r := by
    apply BoundaryLog.supported hr.1 zero_lt_one (fun _ => separated hc hl)
    rw [norm_mul,hc,mul_one]
    linarith only [he.2,ht]
  have hh := quadratic h hc hu hr hn
  rw [Clover.normalized he.1 (norm_pos_iff.mp (zero_lt_one.trans_le hn)),
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he.1] at hh
  apply le_of_mul_le_mul_left _ he.1
  linarith only [hh,pow_le_pow_left₀ (norm_nonneg _) ht 2]

end
end VortexM2.Elm
