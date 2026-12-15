import VortexM2.NearQuadClose

open Set MeasureTheory Filter
namespace VortexM2.NearQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

def source (A : Poly) (Z U : ℂ) := Disk.q A (Disk.shift Z (Complex.log U))

theorem source_holo (A : Poly) (hz : Disk.parameter Z) (hu : Region c U) :
    AnalyticAt ℂ (source A Z) U := by
  have hm : AnalyticAt ℂ (fun X => Disk.shift Z (Complex.log X)) U :=
    analyticAt_const.div (analyticAt_const.sub (analyticAt_const.mul (analyticAt_clog hu.slit)))
      (Disk.dne hz hu.log_bound)
  exact (Disk.q_holo A _).comp (f:=fun X => Disk.shift Z (Complex.log X)) hm

theorem source_real (A : Poly) (hu : 0 < u) (z : ℝ) :
    source A z u = (Flat.profile (Hol.source A) z u:ℂ) := by
  rw [source,← Complex.ofReal_log hu.le]
  exact Disk.sample_real _ _ _

structure Inputs (U P Q : ℂ) : Prop where
  center : Fit U (U*Q)
  minus : Fit (U-1) (U*Q-P)
  plus : Fit (U+1) (U*Q-P)
  left : Fit (U-1) (-P)
  right : Fit (U+1) (-P)
  last : Fit 1 Q
  target : ‖P‖ ≤ 2

theorem inputs (ha : Disk.audit A = true) (hz : Disk.parameter Z) (hu : Region c U) :
    Inputs U (Disk.q A Z) (source A Z U) := by
  have hp := Disk.q_error ha (Disk.in_region hz)
  have hs := Disk.shifted hz hu.log_bound
  have hq : ‖source A Z U-1‖ ≤ 1/40 := Disk.q_error ha hs
  have hd : ‖source A Z U - Disk.q A Z‖ ≤ 1/3584 * ‖Complex.log U‖ :=
    (Disk.q_diff ha hs (Disk.in_region hz)).trans (by
      linarith only [Disk.shift_diff hz hu.log_bound])
  have hn : Near (-1) (-Disk.q A Z) := by
    rw [Near,Complex.ofReal_neg,Complex.ofReal_one,neg_sub_neg,norm_sub_rev]
    exact hp.trans (by norm_num)
  have hj := hu.jump hp hd
  have hc : |c| ≤ 10 := by rw [abs_of_pos hu.pos];linarith only [hu.hi]
  have hl : |c-1| ≤ 10 := by rw [abs_le];constructor <;> linarith only [hu.hi,hu.pos]
  have hr : |c+1| ≤ 10 := by rw [abs_le];constructor <;> linarith only [hu.hi,hu.pos]
  have h0 : Window.gap ≤ |c+1| := hu.lo.trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_abs_self _))
  refine ⟨fit hu.mid_near (hu.upper hq) (hu.lo.trans (le_abs_self _)) hc hc,
    fit hu.left_near hj hu.sep hl hl,fit hu.right_near hj h0 hr hl,
    fit hu.left_near hn hu.sep hl (by norm_num),fit hu.right_near hn h0 hr (by norm_num),
    fit (a:=1) (b:=1) ?_ ?_ (by norm_num [Window.gap]) (by norm_num) (by norm_num),
    Hol.small (hp.trans (by norm_num))⟩
  · norm_num [Near]
  · rw [Near,Complex.ofReal_one,abs_one]
    exact hq.trans (by norm_num)

end
end VortexM2.NearQuad
