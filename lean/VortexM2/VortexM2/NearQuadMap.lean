import VortexM2.NearQuadPlane

open Set MeasureTheory Filter
namespace VortexM2.NearQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

def mid (a b : ℝ) := a+b*(3/2)
def line (a b : ℝ) (T : ℂ) := a+b*T

structure Panel (a b : ℝ) : Prop where
  lo : Window.gap ≤ |b|
  hi : mid a b ≤ 8
  center : |b| ≤ mid a b
  side : |b| ≤ |mid a b-1|

theorem Panel.region (hp : Panel a b) (ht : FarQuad.circle T) :
    Region (mid a b) (line a b T) := by
  have he : line a b T - mid a b = (b:ℂ)*(T-3/2) := by
    unfold line mid
    push_cast
    ring
  have hf : ‖line a b T-mid a b‖ ≤ 5/8 * |b| := by
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  exact ⟨hp.lo.trans hp.center,hp.hi,hp.lo.trans hp.side,
    hf.trans (mul_le_mul_of_nonneg_left hp.center (by norm_num)),
    hf.trans (mul_le_mul_of_nonneg_left hp.side (by norm_num))⟩

theorem Panel.positive (hp : Panel a b) (ht : t ∈ Icc (1:ℝ) 2) : 0 < a+b*t := by
  have he := hp.region (FarQuad.real_circle ht)
  have hf := he.real
  rw [show line a b t = Complex.ofReal (a+b*t) by simp [line],Complex.ofReal_re] at hf
  exact (mul_pos (by norm_num) he.pos).trans_le hf

theorem small (h0 : Window.gap ≤ h) (h1 : h ≤ 1/4) : Panel 0 h := by
  have hh := Window.gi.trans_le h0
  constructor <;> simp only [mid,abs_of_pos hh,zero_add]
  · exact h0
  · linarith only [h1]
  · linarith only [hh]
  · exact (by linarith only [h1] : h ≤ -(h*(3/2)-1)).trans (neg_le_abs _)

theorem left (h0 : Window.gap ≤ h) (h1 : h ≤ 1/4) : Panel 1 (-h) := by
  have hh := Window.gi.trans_le h0
  constructor <;> simp only [mid,abs_neg,abs_of_pos hh]
  · exact h0
  · linarith only [hh]
  · linarith only [h1]
  · exact (by linarith only [hh] : h ≤ -(1+ -h*(3/2)-1)).trans (neg_le_abs _)

theorem right (h0 : Window.gap ≤ h) (h1 : h ≤ 1/2) : Panel 1 h := by
  have hh := Window.gi.trans_le h0
  constructor <;> simp only [mid,abs_of_pos hh]
  · exact h0
  · linarith only [h1]
  · linarith only [hh]
  · exact (by linarith only [hh] : h ≤ 1+h*(3/2)-1).trans (le_abs_self _)

theorem large (h0 : 2 ≤ h) (h1 : h ≤ 4) : Panel 0 h := by
  have hh : 0 < h := by linarith only [h0]
  constructor <;> simp only [mid,abs_of_pos hh,zero_add]
  · exact (by norm_num [Window.gap] : Window.gap ≤ 2).trans h0
  · linarith only [h1]
  · linarith only [h0]
  · exact (by linarith only [h0] : h ≤ h*(3/2)-1).trans (le_abs_self _)

end
end VortexM2.NearQuad
