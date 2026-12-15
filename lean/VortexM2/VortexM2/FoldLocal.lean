import VortexM2.FoldScale

open Set MeasureTheory Filter
namespace VortexM2.Fold
noncomputable section
open Clip
variable {d s t y z x δ r a b : ℝ} {F P C : ℝ → ℝ} {m i j : ℕ}

theorem local_loss (m : ℕ) (h : Ridge.Data F) (hδ : 0 < δ) (hd : d ∈ Ioc 0 Real.pi)
    (hs : Sector.Regular d s) :
    s * |offset m F δ d s| ≤ d * (9/8 * loss m F d (width δ d) s +
      1/8 * extra m F (width δ d) s) := by
  have hr := width_mem hδ hd.1
  have hv : width δ d ≤ d/8 := min_le_right _ _
  have hx := (loss_range m h hd hr hs).1
  have hy := (extra_range m h hr.1 hs.1).1
  have ha : s * loss m F d (width δ d) s ≤ (d*(9/8)) * loss m F d (width δ d) s := by
    rcases le_total s (d+width δ d) with hl|hl
    · exact mul_le_mul_of_nonneg_right (by linarith only [hl,hv]) hx
    rw [loss,outside (Ioc_subset_Icc_self hd) hr hs hl,mul_zero,mul_zero,mul_zero]
  have hb : s * extra m F (width δ d) s ≤ (d*(1/8)) * extra m F (width δ d) s := by
    rcases le_total s (width δ d) with hl|hl
    · exact mul_le_mul_of_nonneg_right (by linarith only [hl,hv]) hy
    rw [extra_out m F hr.1 hs.1 hl,mul_zero,mul_zero]
  have he := abs_sub (loss m F d (width δ d) s) (extra m F (width δ d) s)
  rw [abs_of_nonneg hx,abs_of_nonneg hy] at he
  unfold offset
  linarith only [ha,hb,mul_le_mul_of_nonneg_left he hs.1.1.le]

def envelope (m : ℕ) (F : ℝ → ℝ) (δ d s : ℝ) :=
  9/8 * loss m F d (width δ d) s + 1/8 * extra m F (width δ d) s

theorem env_int (m : ℕ) (h : Ridge.Data F) (hδ : 0 < δ) (hd : d ∈ Ioc 0 Real.pi) :
    Integrable (envelope m F δ d) phaseMeasure :=
  ((loss_int m h hd (width_mem hδ hd.1)).const_mul _).add
    ((extra_int m h (width_mem hδ hd.1).1).const_mul _)

theorem env_le (m : ℕ) (h : Ridge.Data F) (hδ : 0 < δ) (hd : d ∈ Ioc 0 Real.pi) :
    (∫ s, envelope m F δ d s ∂phaseMeasure) ≤ 5*δ := by
  have hr := width_mem hδ hd.1
  have he : width δ d ≤ δ := min_le_left _ _
  have hx := (cost_bounds m h hd hr).2
  have hy := (fee0_bounds (p:=width δ d) m h ⟨hr.1,hr.2.trans hd.2⟩).2
  unfold envelope
  rw [integral_add ((loss_int m h hd hr).const_mul _) ((extra_int m h hr.1).const_mul _),
    integral_const_mul,integral_const_mul]
  unfold cost at hx
  unfold fee0 at hy
  linarith only [hx,hy,he]

theorem drift_le (m : ℕ) (P : ℝ → ℝ) (h : Ridge.Data F) (hδ : 0 < δ) (hd : d ∈ Ioc 0 Real.pi)
    (hs : Sector.Regular d s) :
    |drift m F P δ (d,s)| ≤ |P d*d| * envelope m F δ d s := by
  simp only [drift,abs_mul,abs_of_pos hs.1.1,abs_of_pos hd.1,mul_assoc]
  exact mul_le_mul_of_nonneg_left (local_loss m h hδ hd hs) (abs_nonneg _)

end
end VortexM2.Fold
