import VortexM2.FarQuadSwap

open Set MeasureTheory Filter
namespace VortexM2.FarQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

def scaled (F : ℝ → ℝ) (h t : ℝ) := h*F (h*t)

theorem integral_real (A : Poly) (z : ℝ) (hh : Band h) (ht : t ∈ Icc (1:ℝ) 2) :
    (∫ ξ in (0:ℝ)..1, realLayer A z h t ξ) =
      scaled (Primitive.sectionAt (Hol.source A) z) h t := by
  let p := mellinQ (Hol.source A) z
  let q := Flat.profile (Hol.source A) z (h*t)
  have hu := away hh ht
  have he := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1)
    (M2Tail.euclidean p (h*t)) (h*t*q)
  rw [smul_eq_mul,mul_zero,mul_one] at he
  have hj : realLayer A z h t =
      fun ξ => h*((h*t*q)*M2Tail.euclidean p (h*t) (h*t*q*ξ)) := by
    ext ξ
    change h*(h*t)*q*M2Tail.euclidean p (h*t) (h*t*(ξ*q)) = _
    rw [show h*t*(ξ*q)=h*t*q*ξ by ring]
    ring
  rw [hj,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,he,
    scaled,Primitive.sectionAt,← Primitive.plane_eq (zero_lt_one.trans hu) hu.ne']
  rfl

theorem scale_eq (F : ℝ → ℝ) (h : ℝ) :
    (∫ t in (1:ℝ)..2, scaled F h t) = ∫ u in h..2*h, F u := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a:=(1:ℝ)) (b:=2) F h
  rw [smul_eq_mul,mul_one,mul_comm h 2] at he
  unfold scaled
  rw [intervalIntegral.integral_const_mul,he]

theorem segment (ha : Disk.audit A = true) (hz : Disk.parameter z) (hh : Band h) :
    let F := Primitive.sectionAt (Hol.source A) z
    |(∫ u in h..2*h, F u) - rule (scaled F h)| ≤ error 128 := by
  let F := Primitive.sectionAt (Hol.source A) z
  have hs := swap (G:=realLayer A z h) (layer_meas A z h) (fun _ ht _ hξ =>
    real_bound ha hz hh ht hξ) (fun _ hξ => slice ha hz hh hξ)
  have he : (∫ t in (1:ℝ)..2, ∫ ξ in (0:ℝ)..1, realLayer A z h t ξ) =
      ∫ t in (1:ℝ)..2, scaled F h t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
    exact fun _ ht => integral_real A z hh ht
  rwa [he,rule_congr (F:=fun t => ∫ ξ in (0:ℝ)..1, realLayer A z h t ξ)
    (G:=scaled F h) (fun _ ht => integral_real A z hh ht),scale_eq] at hs

end
end VortexM2.FarQuad
