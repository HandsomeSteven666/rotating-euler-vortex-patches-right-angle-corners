import VortexM2.MomentsFlux

open Set MeasureTheory Filter
namespace VortexM2.Moments
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
open FarQuad (rule error circle)
variable {A H : Poly} {G : ℝ → ℝ} {M c h ξ ε : ℝ} {X Z T : ℂ} {n i j : ℕ}

theorem area_cell (ht : Atlas.test A = true) (hg : Frame (Hol.source A) G M)
    (hm : 2 ≤ m) (p : Panel a h) : Cell (area m G) a h 10000 := by
  let V := fun t ξ => layer m G ξ (arg a h t)
  have hf : Measurable (fun x : ℝ × ℝ => V x.1 x.2) := by
    have hG := hg.meas
    unfold V layer Tail.mass Sector.weight kernelU kernelN arg
    fun_prop
  have hb (t) (ht' : t ∈ Icc (1:ℝ) 2) (ξ) (hξ : ξ ∈ Icc (0:ℝ) 1) : ‖V t ξ‖ ≤ 10000 := by
    have hr := p.region (FarQuad.real_circle ht')
    rw [line_real] at hr
    have he := (Atlas.flux_bound ht hg hm hr hξ).2
    rw [Atlas.flux_real hg (p.real ht') m ξ,Complex.norm_real] at he
    exact he
  have he := FarQuad.swap hf hb (c:=error 10000)
    (fun _ hξ => layer_cell ht hg hm p hξ)
  have hr (t) (ht' : t ∈ Icc (1:ℝ) 2) :
      (∫ ξ in (0:ℝ)..1, V t ξ) = area m G (arg a h t) := area_eq hm _ (p.real ht')
  have hi : (∫ t in (1:ℝ)..2, ∫ ξ in (0:ℝ)..1, V t ξ) =
      ∫ t in (1:ℝ)..2, area m G (arg a h t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
    exact hr
  unfold Cell
  rwa [hi,FarQuad.rule_congr (F:=fun t => ∫ ξ in (0:ℝ)..1, V t ξ)
    (G:=fun t => area m G (arg a h t)) hr] at he

end
end VortexM2.Moments
