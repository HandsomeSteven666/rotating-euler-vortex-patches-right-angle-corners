import VortexM2.BridgeLog

open Set MeasureTheory Filter
namespace VortexM2.Bridge
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ}

def polynomial (P : ℝ → ℝ) (z : ℝ) := 2*P z - z*(P z)^2
def scalar (m : ℕ) (P G : ℝ → ℝ) (z : ℝ) :=
  Tail.rate m * Tail.momentA m G Tail.cut + polynomial P z +
    (1-(mellinQ P z)^2)*codeB m P G z

theorem divergence (h : Tiny d) (P : ℝ → ℝ) :
    (1-(mellinQ P (centerZ d))^2)*ell d = polynomial P (centerZ d) := by
  have hp : 0 < ell d := by linarith only [h.ell_low]
  rw [z_eq h.angle,polynomial]
  exact mellin_log_divergence_cancellation (P:=P ((ell d)⁻¹)) hp.ne'

theorem shift_error (hg : Frame P G Y) (h : Tiny d) (hm : 2 ≤ m) :
    |(1-(G d/d)^2)*Tail.momentB m G (start d) -
      (polynomial P (centerZ d) + (1-(mellinQ P (centerZ d))^2)*codeB m P G (centerZ d))| ≤
    648/R + 10080*Tail.cut := by
  have he : |1-(mellinQ P (centerZ d))^2| ≤ 16 := by
    have ha := pow_le_pow_left₀ (abs_nonneg _) (hg.q (zmem h.angle)) 2
    rw [sq_abs] at ha
    rw [abs_le]
    constructor <;> linarith only [ha,sq_nonneg (mellinQ P (centerZ d))]
  have hb := mul_le_mul he (code_error hg h hm) (abs_nonneg _) (by norm_num)
  have ht := (Tail.bounds m hg.meas hg.cap h.rng).2
  have hv := mul_le_mul (ratio_sq hg h.angle) ht (abs_nonneg _)
    (mul_nonneg (by norm_num) h.angle.1.le)
  rw [← abs_mul] at hb hv
  have hd := h.angle.1
  rw [show 9*d*(72/start d) = 648/R by rw [start];have := rp;field_simp;ring] at hv
  rw [← divergence h]
  have hc := (abs_sub _ _).trans (add_le_add hb hv)
  rw [add_comm (648/R) (10080*Tail.cut)]
  convert hc using 1
  · congr 1
    ring
  ring

end
end VortexM2.Bridge
