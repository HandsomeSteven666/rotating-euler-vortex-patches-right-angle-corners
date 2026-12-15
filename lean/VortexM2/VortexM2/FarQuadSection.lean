import VortexM2.FarQuadMatch
import VortexM2.FarQuadRule

open Set MeasureTheory Filter
namespace VortexM2.FarQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

theorem node (i : Fin 32) : 1+gauss32Node i ∈ Icc (1:ℝ) 2 := by
  obtain ⟨ha,hb⟩ := gauss32Node_interior i
  constructor <;> linarith only [ha,hb]

theorem rule_congr {G : ℝ → ℝ} (he : ∀ t ∈ Icc (1:ℝ) 2, F t = G t) : rule F = rule G :=
  Finset.sum_congr rfl fun i _ => congrArg (gauss32Weight i * ·) (he _ (node i))

theorem real_bound (ha : Disk.audit A = true) (hz : Disk.parameter z)
    (hh : Band h) (ht : t ∈ Icc (1:ℝ) 2) (hξ : ξ ∈ Icc (0:ℝ) 1) :
    ‖realLayer A z h t ξ‖ ≤ 128 := by
  have he := layer_le ha hz hh hξ (real_circle ht)
  rwa [layer_real A hh ht,Complex.norm_real] at he

theorem slice (ha : Disk.audit A = true) (hz : Disk.parameter z)
    (hh : Band h) (hξ : ξ ∈ Icc (0:ℝ) 1) :
    |(∫ t in (1:ℝ)..2, realLayer A z h t ξ) - rule (fun t => realLayer A z h t ξ)| ≤
    error 128 := by
  have hv := gauss (f:=layer A z h ξ) (fun _ ht => layer_holo ha hz hh hξ ht)
    (fun _ ht => layer_le ha hz hh hξ ht)
  have he (t) (ht : t ∈ Icc (1:ℝ) 2) : (layer A z h ξ t).re = realLayer A z h t ξ := by
    rw [layer_real A hh ht,Complex.ofReal_re]
  have hf : (∫ t in (1:ℝ)..2, (layer A z h ξ t).re) =
      ∫ t in (1:ℝ)..2, realLayer A z h t ξ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
    exact he
  rwa [hf,rule_congr (F:=fun t => (layer A z h ξ t).re)
    (G:=fun t => realLayer A z h t ξ) he] at hv

theorem layer_meas (A : Poly) (z h : ℝ) :
    Measurable (fun p : ℝ × ℝ => realLayer A z h p.1 p.2) := by
  have hp : Measurable (Hol.source A) := (centerPolynomial_continuous _).measurable
  unfold realLayer M2Tail.euclidean Flat.profile mellinQ shift
  fun_prop

end
end VortexM2.FarQuad
