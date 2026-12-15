import VortexM2.FarQuadDomain

open Set MeasureTheory Filter
namespace VortexM2.FarQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

theorem log_bound (hu : 7 ≤ ‖U‖ ∧ ‖U‖ ≤ 2*R) : ‖Complex.log U‖ ≤ 48 := by
  have hh := Real.log_le_log (by linarith only [hu.1] : 0 < ‖U‖) hu.2
  rw [Real.log_mul two_pos.ne' rp.ne'] at hh
  have he : |Real.log ‖U‖| ≤ 44 := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith only [hu.1] : 1 ≤ ‖U‖))]
    linarith only [hh,Real.log_two_lt_d9,logR]
  exact (Hol.log_bound _ he).trans (by norm_num)

theorem slit (hh : Band h) (ht : circle T) : (h:ℂ)*T ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_pos hh.pos (lt_of_lt_of_le (by norm_num) ht.real)

def source (A : Poly) (Z : ℂ) (h : ℝ) (T : ℂ) :=
  Disk.q A (Disk.shift Z (Complex.log (h*T)))

theorem source_holo (A : Poly) (hz : Disk.parameter Z) (hh : Band h) (ht : circle T) :
    AnalyticAt ℂ (source A Z h) T := by
  have hf : AnalyticAt ℂ (fun X : ℂ => h*X) T := analyticAt_const.mul analyticAt_id
  have hl := (analyticAt_clog (slit hh ht)).comp (f:=fun X : ℂ => h*X) hf
  have hm : AnalyticAt ℂ (fun X : ℂ => Disk.shift Z (Complex.log (h*X))) T :=
    analyticAt_const.div (analyticAt_const.sub (analyticAt_const.mul hl))
      (Disk.dne hz (log_bound (scale hh ht)))
  exact (Disk.q_holo A _).comp (f:=fun X : ℂ => Disk.shift Z (Complex.log (h*X))) hm

theorem source_close (ha : Disk.audit A = true) (hz : Disk.parameter Z)
    (hh : Band h) (ht : circle T) : ‖source A Z h T - 1‖ ≤ 1/40 :=
  Disk.q_error ha (Disk.shifted hz (log_bound (scale hh ht)))

theorem source_real (A : Poly) (hh : Band h) (ht : t ∈ Icc (1:ℝ) 2) (z : ℝ) :
    source A z h t = (Flat.profile (Hol.source A) z (h*t) : ℂ) := by
  rw [source,← Complex.ofReal_mul,← Complex.ofReal_log
    (mul_nonneg hh.pos.le (zero_le_one.trans ht.1))]
  exact Disk.sample_real _ _ _

end
end VortexM2.FarQuad
