import VortexM2.NearQuadMap

open Set MeasureTheory Filter
namespace VortexM2.NearQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

open FarQuad (circle rule error scaled)

def column (A : Poly) (Z U : ℂ) := plane U (Disk.q A Z) (source A Z U)

theorem column_holo (ha : Disk.audit A = true) (hz : Disk.parameter Z) (hu : Region c U) :
    AnalyticAt ℂ (column A Z) U :=
  plane_holo (f:=id) (g:=fun _ => Disk.q A Z) (k:=source A Z)
    analyticAt_id analyticAt_const (source_holo A hz hu) (inputs ha hz hu)

theorem real_eq (A : Poly) (hu : 0 < u) (z : ℝ) :
    column A z u = (Primitive.sectionAt (Hol.source A) z u:ℂ) := by
  rw [column,source_real A hu,Disk.q_real,plane_real]
  rfl

theorem segment (ha : Disk.audit A = true) (hz : Disk.parameter z) (hp : Panel a b) :
    let F := Primitive.sectionAt (Hol.source A) z
    |(∫ t in (1:ℝ)..2, F (a+b*t)) - rule (fun t => F (a+b*t))| ≤ error 15000 := by
  let f := fun T => column A z (line a b T)
  have hf (T : ℂ) (ht : circle T) : AnalyticAt ℂ f T :=
    (column_holo ha hz (hp.region ht)).comp (f:=line a b)
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  have hb (T : ℂ) (ht : circle T) : ‖f T‖ ≤ 15000 := plane_le (inputs ha hz (hp.region ht))
  have hg := FarQuad.gauss hf hb
  let F := Primitive.sectionAt (Hol.source A) z
  have he (t) (ht : t ∈ Icc (1:ℝ) 2) : (f t).re = F (a+b*t) := by
    unfold f
    rw [show line a b t = Complex.ofReal (a+b*t) by simp [line],
      real_eq A (hp.positive ht),Complex.ofReal_re]
  have hi : (∫ t in (1:ℝ)..2, (f t).re) = ∫ t in (1:ℝ)..2, F (a+b*t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
    exact he
  rwa [hi,FarQuad.rule_congr (F:=fun t => (f t).re) (G:=fun t => F (a+b*t)) he] at hg

theorem rule_const_mul (F : ℝ → ℝ) (h : ℝ) :
    rule (scaled F h) = h*rule (fun t => F (h*t)) := by
  unfold rule scaled
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem scale_error (hh : 0 < h)
    (he : |(∫ t in (1:ℝ)..2, F (h*t)) - rule (fun t => F (h*t))| ≤ c) :
    |(∫ u in h..2*h, F u) - rule (scaled F h)| ≤ h*c := by
  rw [← FarQuad.scale_eq,rule_const_mul]
  unfold scaled
  rw [intervalIntegral.integral_const_mul,
    ← mul_sub,abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left he hh.le

end
end VortexM2.NearQuad
