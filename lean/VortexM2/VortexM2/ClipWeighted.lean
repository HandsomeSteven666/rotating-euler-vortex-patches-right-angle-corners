import VortexM2.ClipLoss
import VortexM2.RidgeIntegrate

open Set MeasureTheory Filter
namespace VortexM2.Clip
noncomputable section
variable {d s y t x z a b r u v : ℝ} {F C : ℝ → ℝ} {m i j : ℕ}

def loss (m : ℕ) (F : ℝ → ℝ) (d r s : ℝ) :=
  Sector.weight m (F s) * excess d r (F d) s (F s)

theorem loss_range (m : ℕ) (h : Ridge.Data F) (hd : d ∈ Ioc 0 Real.pi)
    (hr : r ∈ Ioc 0 d) (hs : Sector.Regular d s) :
    loss m F d r s ∈ Icc 0 (fee d r s) := by
  have hx := excess_bounds (Ioc_subset_Icc_self hd) hr hs (F d) (F s)
  exact ⟨mul_nonneg (Real.exp_pos _).le hx.1,(mul_le_of_le_one_left hx.1
    (Sector.weight_le m (h.range s hs.1).1)).trans hx.2⟩

theorem loss_meas (m : ℕ) (h : Ridge.Data F) (d r : ℝ) :
    Measurable (loss m F d r) := by
  have hf := h.meas
  unfold loss Sector.weight excess drop kernelDminus kernelDplus
  fun_prop

theorem loss_int (m : ℕ) (h : Ridge.Data F) (hd : d ∈ Ioc 0 Real.pi) (hr : r ∈ Ioc 0 d) :
    Integrable (loss m F d r) phaseMeasure := by
  refine (fee_int d r).mono' (loss_meas m h d r).aestronglyMeasurable ?_
  filter_upwards [Sector.regular_ae d] with s hs
  have he := loss_range m h hd hr hs
  rw [Real.norm_eq_abs,abs_of_nonneg he.1]
  exact he.2

def cost (m : ℕ) (F : ℝ → ℝ) (d r : ℝ) := ∫ s, loss m F d r s ∂phaseMeasure

theorem cost_bounds (m : ℕ) (h : Ridge.Data F) (hd : d ∈ Ioc 0 Real.pi) (hr : r ∈ Ioc 0 d) :
    cost m F d r ∈ Icc 0 (4*r) := by
  constructor
  · exact integral_nonneg_of_ae ((Sector.regular_ae d).mono fun _ hs => (loss_range m h hd hr hs).1)
  exact (integral_mono_ae (loss_int m h hd hr) (fee_int d r)
    ((Sector.regular_ae d).mono fun _ hs => (loss_range m h hd hr hs).2)).trans_eq (fee_mass hd.2 hr)

end
end VortexM2.Clip
