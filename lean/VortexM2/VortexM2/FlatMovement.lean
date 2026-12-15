import VortexM2.FlatMagnitude
import VortexM2.FlatHeight

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

theorem lift_mem (hu : 0 < u) (ha : a ∈ Icc (0:ℝ) 5) : u*a ∈ Icc 0 (5*u) :=
  ⟨mul_nonneg hu.le ha.1,by linarith only [mul_le_mul_of_nonneg_left ha.2 hu.le]⟩

theorem height_le (h : Tiny d) (hu : u ∈ Ioc 0 R) (hn : u ≠ 1) (hp : p ∈ Icc (0:ℝ) 2)
    (ha : a ∈ Icc (0:ℝ) 5) (hb : b ∈ Icc (0:ℝ) 5) :
    |M2Tail.column p u a - M2Tail.column p u b| ≤ 5*hull u * |a-b| := by
  have hi := (continuous_e hu.1 hn p).intervalIntegrable (μ:=volume)
  rw [M2Tail.column,M2Tail.column,intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _),
    ← Real.norm_eq_abs]
  have he : ∀ v ∈ uIoc (u*b) (u*a), ‖M2Tail.euclidean p u v‖ ≤ 5*hull u/u := by
    intro v hv
    rw [Real.norm_eq_abs,le_div_iff₀ hu.1,mul_comm]
    exact norm_e h hu hn hp (uIcc_subset_Icc (lift_mem hu.1 hb) (lift_mem hu.1 ha)
      (uIoc_subset_uIcc hv))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const he).trans_eq ?_
  rw [← mul_sub,abs_mul,abs_of_pos hu.1,← mul_assoc,div_mul_cancel₀ _ hu.1.ne']

def localModel (P : ℝ → ℝ) (z u : ℝ) :=
  M2Tail.column (mellinQ P z) u (profile P z u)

theorem movement (hg : Frame P G Y) (hl : Lip P) (h : Tiny d) (hu : u ∈ Ioc 0 R) (hn : u ≠ 1) :
    |slice G d u - localModel P (centerZ d) u| ≤ 42*start d*hull u := by
  have hd := h.angle.1
  have hp : 0 ≤ hull u := by linarith only [hull_lo u]
  have ht := close_target hg h
  have ha : G d/d ∈ Icc (0:ℝ) 2 := ⟨div_nonneg ht.1 hd.le,(div_le_iff₀ hd).mpr ht.2⟩
  have hx : d*u ∈ Ioc 0 Real.pi := ⟨mul_pos hd hu.1,
    (mul_le_mul_of_nonneg_left hu.2 hd.le).trans ((mul_comm d R).trans_le h.rng.2)⟩
  have hs : G (d*u)/(d*u) ∈ Icc (0:ℝ) 5 := ⟨div_nonneg (hg.cap _ hx).1 hx.1.le,
    (div_le_iff₀ hx.1).mpr (hg.cap _ hx).2.2⟩
  have hz := q_bound hg (shift_range h.zsmall (Real.log_le_log hu.1 hu.2))
  have hb : profile P (centerZ d) u ∈ Icc 0 5 := ⟨hz.1,hz.2.trans (by norm_num)⟩
  have he := (height_le h hu hn ha hs hb).trans
    (mul_le_mul_of_nonneg_left (height_error hg hl h hu) (by positivity : 0 ≤ 5*hull u))
  have hc : mellinQ P (centerZ d) ∈ Icc 0 2 :=
    q_bound hg ⟨h.zsmall.1,h.zsmall.2.trans (by norm_num)⟩
  have hf := (target_error hu hn ha hc (lift_mem hu.1 hb)).trans
    (mul_le_mul_of_nonneg_left ((hg.ratio h.angle).trans h.below) (by positivity : 0 ≤ 2*hull u))
  rw [slice,localModel]
  exact ((abs_sub_le _ _ _).trans (add_le_add he hf)).trans_eq (by ring)

end
end VortexM2.Flat
