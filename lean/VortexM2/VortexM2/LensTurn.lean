import VortexM2.LensRoots
import VortexM2.LensMotion

open Set MeasureTheory Filter
namespace VortexM2.Lens
noncomputable section
open Sector PanelTrace
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j i : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open BoundaryLog

theorem turn_near (hm : 2 ≤ m) (hd : d ≤ 1/2^24) (hx : ‖X‖ ≤ 193*d)
    (hy : ‖Y‖ ≤ 290*d) (k : ℕ) :
    ‖turn m k X Y-root m k‖ ≤ 1024*d := by
  have he : turn m k X Y = root m k * Complex.exp ((X*Complex.I-Y)/m) := by
    unfold root turn
    rw [← Complex.exp_add]
    congr 1
    ring
  have hv : ‖(X*Complex.I-Y)/m‖ ≤ 512*d := by
    rw [norm_div,Complex.norm_natCast]
    refine (div_le_self (norm_nonneg _) (by exact_mod_cast (show 1 ≤ m by omega))).trans ?_
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one]
    linarith only [hx,hy,norm_nonneg X]
  rw [he,← mul_sub_one,norm_mul,root_norm,one_mul]
  exact exp_delta hv hd

theorem link_near (hm : 2 ≤ m) (hd : d ≤ 1/2^24) (hx : |x| ≤ d)
    (hy : |t| ≤ 2*d) (hz : ‖Z‖ ≤ 192*d) (hf : ‖Atlas.graph A Z‖ ≤ 288*d) (k : ℕ) :
    ‖argument A m k x t Z - (1-root m k)‖ ≤ 1024*d := by
  rw [argument,sub_sub_sub_cancel_left,norm_sub_rev]
  apply turn_near hm hd
  · refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hx,hz]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith only [hy,hf]

theorem link_difference (hm : 2 ≤ m) (hd : d ≤ 1/2^24) (hs : 0 < d) (hx : |x| ≤ d)
    (hy : |t| ≤ 2*d) (hz : ‖Z‖ ≤ 192*d) (hf : ‖Atlas.graph A Z‖ ≤ 288*d)
    (hk : (root m k).re ≤ 0) :
    ‖link A m k x t Z - link A m k 0 0 Z‖ ≤ 4096*d := by
  have ha := link_near hm hd hx hy hz hf k
  have hb := link_near (x:=0) (t:=0) hm hd (by simpa using hs.le)
    (by rw [abs_zero];positivity) hz hf k
  have he (W : ℂ) (hw : ‖W-(1-root m k)‖ ≤ 1024*d) : 1/2 ≤ W.re := by
    have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans hw)).1
    rw [Complex.sub_re,Complex.sub_re,Complex.one_re] at hh
    linarith only [hh,hd,hk]
  refine (log_diff (he _ ha) (he _ hb)).trans ?_
  have hh := norm_sub_le_norm_sub_add_norm_sub (argument A m k x t Z)
    (1-root m k) (argument A m k 0 0 Z)
  rw [norm_sub_rev (1-root m k)] at hh
  linarith only [hh,ha,hb]

end
end VortexM2.Lens
