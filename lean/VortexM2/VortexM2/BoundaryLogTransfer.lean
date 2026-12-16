import VortexM2.BoundaryLogSnap

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {J : ℂ → ℂ}

theorem diff_bound (hr : r ∈ Icc (0:ℝ) 1) (hc : ‖c‖ ≤ 1) : ‖(r:ℂ)-c‖ ≤ 2 := by
  simpa only [sub_eq_add_neg] using sum_bound hr (c := -c) (by rwa [norm_neg])

theorem argument_le (hc : ‖c‖ = 1) (hv : ‖1-u‖ ≤ 6*d)
    (hz : Clear (d/2^100) ((r:ℂ)-c)) : ‖(r:ℂ)-u*c‖ ≤ 2^103 * ‖(r:ℂ)-c‖ := by
  rw [show (r:ℂ)-u*c = (r:ℂ)-c+(1-u)*c by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,hc,mul_one]
  linarith only [hz.norm_le,hv,norm_nonneg ((r:ℂ)-c)]

theorem transfer (hj : LogApprox J) (hz : Clear (1/2^300) z) (hv : Clear (1/2^300) v)
    (h : ‖v‖ ≤ 2^103 * ‖z‖) (ha : ‖z‖ ≤ 2) (hb : ‖v‖ ≤ 2) :
    ‖v‖ * ‖(J v-J z)-(Complex.log v-Complex.log z)‖ ≤ 2^106 * unitError := by
  have he := mul_le_mul_of_nonneg_right h (norm_nonneg (J z-Complex.log z))
  rw [mul_assoc] at he
  have hu := he.trans (mul_le_mul_of_nonneg_left (hj z hz ha) (by positivity))
  rw [sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
  rw [mul_add]
  linarith only [hj v hv hb,hu,unit_pos]

def evalPiece (J : ℂ → ℂ) (u c : ℂ) (r : ℝ) :=
  ((r:ℂ)^2-(u*c)^2)*(J ((r:ℂ)-u*c) - J ((r:ℂ)-c)) - (1-u)*c*((r:ℂ)+c)

theorem evalPiece_error (hj : LogApprox J) (hr : r ∈ Icc (0:ℝ) 1)
    (hc : ‖c‖ = 1) (hu : ‖u‖ ≤ 1) (hv : ‖1-u‖ ≤ 6*d) (hd : 1/2^300 ≤ d/2^100)
    (hz : Clear (d/2^100) ((r:ℂ)-c)) (hw : Clear (d/2^100) ((r:ℂ)-u*c)) :
    ‖evalPiece J u c r - piece u c r‖ ≤ 2^107 * unitError := by
  have hn : ‖u*c‖ ≤ 1 := by rwa [norm_mul,hc,mul_one]
  have ht := transfer hj (fun t h => hd.trans (hz t h)) (fun t h => hd.trans (hw t h))
    (argument_le hc hv hz) (diff_bound hr hc.le) (diff_bound hr hn)
  rw [evalPiece,piece,delta,sub_sub_sub_cancel_right,← mul_sub,sq_sub_sq,mul_assoc,norm_mul,
    norm_mul ((r:ℂ)-u*c)]
  exact (mul_le_mul (sum_bound hr hn) ht (by positivity) (by norm_num)).trans_eq (by ring)

end
end VortexM2.BoundaryLog
