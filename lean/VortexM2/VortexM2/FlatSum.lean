import VortexM2.FlatScaling

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

theorem close_target (hg : Frame P G Y) (h : Tiny d) : G d ∈ Icc 0 (2*d) := by
  have hd := h.angle.1
  have hz := h.zsmall
  have he := (abs_le.mp (hg.bound _ (zmem h.angle))).1
  have hu : mellinQ P (centerZ d) ≤ 2 := by
    unfold mellinQ
    linarith only [mul_le_mul_of_nonneg_left he hz.1.le,hz.2]
  refine ⟨(hg.cap d h.angle).1,?_⟩
  rw [hg.graph d h.angle]
  have ha := Wall.qrange (Ioc_subset_Icc_self h.angle)
  linarith only [mul_le_mul_of_nonneg_left hu ((half_pos hd).le.trans ha.1),ha.2]

theorem slice_int (hg : Frame P G Y) (h : Tiny d) :
    IntervalIntegrable (slice G d) volume 0 R := by
  have hd := h.angle.1
  have hi := (compare (m:=2) (by decide) hg h (close_target hg h)).1.comp_mul_left d
  rw [zero_div,start,mul_div_cancel_right₀ _ hd.ne'] at hi
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le rp.le]
  have hf : Integrable (fun u => d * slice G d u) (volume.restrict (Ioc 0 R)) :=
    hi.1.congr (scaled hd G)
  exact (hf.const_mul d⁻¹).congr (Eventually.of_forall fun _ => inv_mul_cancel_left₀ hd.ne' _)

theorem replace_window (hg : Frame P G Y) (hm : m = 2 ∨ m = 3) (h : Tiny d) :
    |window m G d - localIntegral G d| ≤ 1/10^12 := by
  have he := (compare (m:=m) (by omega) hg h (close_target hg h)).2
  rw [Tail.crop hm h.angle h.rng,window_eq hm h,scale_out h.angle.1,
    ← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm (1/10^12:ℝ)] at he
  exact le_of_mul_le_mul_left he (pow_pos h.angle.1 2)

def value (m : ℕ) (P G : ℝ → ℝ) (d : ℝ) :=
  localIntegral G d + scalar m P G (centerZ d)

theorem approximation (hg : Frame P G Y) (hm : m = 2 ∨ m = 3) (h : Tiny d) :
    |Pivot.total m G d - value m P G d| ≤ 2/10^12 := by
  have ha := reduction hg hm h
  have hb := replace_window hg hm h
  rw [reduced] at ha
  rw [value,abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

end
end VortexM2.Flat
