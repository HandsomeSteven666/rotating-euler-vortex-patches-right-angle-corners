import VortexM2.FarQuadTrace
import VortexM2.ComplexLogLipschitz

open Set MeasureTheory Filter
namespace VortexM2.NearQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

def Near (a : ℝ) (X : ℂ) := ‖X-a‖ ≤ 17/25*|a|
def Cone (X : ℂ) := ‖X‖^2 ≤ 128*(X^2).re

theorem Near.size (hx : Near a X) : ‖X‖ ≤ 2*|a| := by
  have he := norm_add_le (X-a) (a:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at he
  unfold Near at hx
  linarith only [he,hx,abs_nonneg a]

theorem Near.real (hx : Near a X) : a^2 ≤ 32*(X^2).re := by
  have he := pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,sub_zero,mul_pow,sq_abs] at he
  rw [pow_two X,Complex.mul_re]
  nlinarith only [he,sq_nonneg (2*X.re-a),sq_nonneg a]

theorem Near.cone (hx : Near a X) : Cone X := by
  have he := pow_le_pow_left₀ (norm_nonneg _) hx.size 2
  rw [mul_pow,sq_abs] at he
  unfold Cone
  linarith only [he,hx.real]

theorem Cone.pos (hx : Cone X) : 0 ≤ (X^2).re := by
  unfold Cone at hx
  linarith only [hx,sq_nonneg ‖X‖]

structure Fit (V X : ℂ) : Prop where
  height : Cone X
  axis : Cone V
  lo : Window.gap^2 ≤ 32*(V^2).re
  hi : ‖V‖ ≤ 20
  size : ‖X‖ ≤ 20

theorem fit (hv : Near a V) (hx : Near b X) (ha : Window.gap ≤ |a|)
    (ha' : |a| ≤ 10) (hb : |b| ≤ 10) : Fit V X := by
  have ht := pow_le_pow_left₀ Window.gi.le ha 2
  rw [sq_abs] at ht
  exact ⟨hx.cone,hv.cone,ht.trans hv.real,hv.size.trans (by linarith only [ha']),
    hx.size.trans (by linarith only [hb])⟩

theorem Fit.positive (h : Fit V X) : 0 < (V^2).re := by
  linarith only [pow_pos Window.gi 2,h.lo]

theorem Fit.ne (h : Fit V X) : V ≠ 0 := by
  have he := h.positive
  rintro rfl
  simp at he

end
end VortexM2.NearQuad
