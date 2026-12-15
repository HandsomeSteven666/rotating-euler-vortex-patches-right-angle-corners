import VortexM2.FarQuadDomain

open Set MeasureTheory Filter
namespace VortexM2.FarQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

def rule (F : ℝ → ℝ) :=
  ∑ i : Fin 32, gauss32Weight i * F (1+gauss32Node i)

def error (b : ℝ) := (8/2^64)*b

theorem gauss (hf : ∀ T, circle T → AnalyticAt ℂ f T)
    (hb : ∀ T, circle T → ‖f T‖ ≤ b) :
    |(∫ t in (1:ℝ)..2, (f t).re) - rule (fun t => (f t).re)| ≤ error b := by
  let g := fun z : ℂ => f ((3+z)/2)
  have he : joukowskiPull g = fun T => f ((3+(T+T⁻¹)/2)/2) := rfl
  have hp : AnalyticOnNhd ℂ (joukowskiPull g) unitAnnulus := by
    rw [he]
    intro T hT
    have ht : T ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (Disk.radii hT).1)
    have hi : AnalyticAt ℂ (fun X : ℂ => (X+X⁻¹)/2) T :=
      (analyticAt_id.add (analyticAt_id.inv ht)).div analyticAt_const two_ne_zero
    exact (hf _ (barrel hT)).comp (f:=fun X : ℂ => (3+(X+X⁻¹)/2)/2)
      ((analyticAt_const.add hi).div analyticAt_const two_ne_zero)
  have hq : ∀ T ∈ unitAnnulus, ‖joukowskiPull g T‖ ≤ b :=
    fun _ hT => hb _ (barrel hT)
  have heq (s : ℝ) : g ((2*s-1:ℝ):ℂ) = f ((1+s:ℝ):ℂ) := by
    unfold g
    push_cast
    congr 1
    ring
  have hj : IntervalIntegrable (fun s : ℝ => (g ((2*s-1:ℝ):ℂ)).re) volume 0 1 := by
    simp_rw [heq]
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro s hs
    have hi := (hf _ (real_circle (show 1+s ∈ Icc (1:ℝ) 2 from
      ⟨by linarith only [hs.1],by linarith only [hs.2]⟩))).continuousAt
    have hl : ContinuousAt (fun x : ℝ => ((1+x:ℝ):ℂ)) s := by fun_prop
    have h0 : ContinuousAt (fun y : ℝ => f ((1+y:ℝ):ℂ)) s :=
      hi.comp (f:=fun y : ℝ => ((1+y:ℝ):ℂ)) hl
    exact (Complex.continuous_re.continuousAt.comp (f:=fun y : ℝ => f ((1+y:ℝ):ℂ)) h0).continuousWithinAt
  have hh := gauss32_analytic_error hp hq hj
  simp_rw [heq] at hh
  rw [intervalIntegral.integral_comp_add_left (fun t : ℝ => (f t).re) 1,add_zero,
    show (1:ℝ)+1=2 by norm_num] at hh
  exact hh

end
end VortexM2.FarQuad
