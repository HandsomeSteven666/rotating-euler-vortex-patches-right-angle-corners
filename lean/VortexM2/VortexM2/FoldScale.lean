import VortexM2.ClipSmooth

open Set MeasureTheory Filter
namespace VortexM2.Fold
noncomputable section
open Clip
variable {d s t y z x δ r a b : ℝ} {F P C : ℝ → ℝ} {m i j : ℕ}

def width (δ d : ℝ) := min δ (d/8)
def offset (m : ℕ) (F : ℝ → ℝ) (δ d s : ℝ) :=
  loss m F d (width δ d) s - extra m F (width δ d) s

def drift (m : ℕ) (F P : ℝ → ℝ) (δ : ℝ) (p : ℝ × ℝ) :=
  P p.1 * (p.2 * offset m F δ p.1 p.2)

def approx (m : ℕ) (F P : ℝ → ℝ) (δ s : ℝ) :=
  P s * s * area m F s (width δ s) (width δ s) -
    ∫ t, P t * reduced m F t (width δ t) (width δ t) s ∂phaseMeasure

theorem width_mem (hδ : 0 < δ) (hd : 0 < d) : width δ d ∈ Ioc 0 d :=
  ⟨lt_min hδ (by positivity),(min_le_right _ _).trans (by linarith)⟩

theorem area_gap (m : ℕ) (h : Ridge.Data F) (hδ : 0 < δ) (hd : d ∈ Ioc 0 Real.pi) :
    |Scalar.total m F d - area m F d (width δ d) (width δ d)| ≤ 4*δ := by
  have hr := width_mem hδ hd.1
  rw [total_eq m h hd hr,area_eq m h hd hr hr.1]
  have hx := cost_bounds m h hd hr
  have hy := fee0_bounds (p:=width δ d) m h ⟨hr.1,hr.2.trans hd.2⟩
  have he : width δ d ≤ δ := min_le_left _ _
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,he]

theorem drift_eq (m : ℕ) (F P : ℝ → ℝ) (δ d s : ℝ) :
    P d * reduced m F d (width δ d) (width δ d) s =
      P d * (s * Low.density m F d s) - drift m F P δ (d,s) := by
  rw [reduced_eq,raw_eq]
  unfold drift offset
  dsimp only
  ring

theorem drift_meas (m : ℕ) (h : Ridge.Data F) (hp : Measurable P) (δ : ℝ) :
    Measurable (drift m F P δ) := by
  have hf := h.meas
  unfold drift offset loss extra width Sector.weight excess drop limit kernelDminus kernelDplus kernelN
  fun_prop

end
end VortexM2.Fold
