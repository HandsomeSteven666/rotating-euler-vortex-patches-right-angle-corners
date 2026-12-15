import VortexM2.ClipOrigin

open Set MeasureTheory Filter
namespace VortexM2.Clip
noncomputable section
variable {d s y t x z a b r u v : ℝ} {F C : ℝ → ℝ} {m i j : ℕ}

variable {p : ℝ}

def kernel (d r p t s y : ℝ) :=
  2*t + 2*Real.log (max (kernelN s y) (limit p)) -
    Real.log (max (kernelDminus d t s y) (limit r))
    - Real.log (max (kernelDplus d t s y) (limit r))

def layer (m : ℕ) (F : ℝ → ℝ) (d r p s : ℝ) :=
  Sector.weight m (F s) * kernel d r p (F d) s (F s)

def reduced (m : ℕ) (F : ℝ → ℝ) (d r p s : ℝ) := s*layer m F d r p s -
  2*Sector.height m (F d) * (s*(Sector.weight m (F s)*kernelU s (F s)))

def area (m : ℕ) (F : ℝ → ℝ) (d r p : ℝ) := ∫ s, layer m F d r p s ∂phaseMeasure

theorem layer_eq (m : ℕ) (F : ℝ → ℝ) (d r p s : ℝ) :
    layer m F d r p s = row m F d r s + extra m F p s := by
  unfold layer row kernel soft extra drop
  ring

theorem reduced_eq (m : ℕ) (F : ℝ → ℝ) (d r p s : ℝ) :
    reduced m F d r p s = raw m F d r s + s * extra m F p s := by
  rw [reduced,layer_eq,raw]
  ring

theorem area_eq (m : ℕ) (h : Ridge.Data F) (hd : d ∈ Ioc 0 Real.pi)
    (hr : r ∈ Ioc 0 d) (hp : 0 < p) :
    area m F d r p = mass m F d r + fee0 m F p := by
  rw [area,mass,fee0,← integral_add (row_int m h hd hr) (extra_int m h hp)]
  exact integral_congr_ae (Eventually.of_forall (layer_eq m F d r p))

theorem reduced_int (h : Ridge.Data F) (hd : d ∈ Ioc 0 Real.pi)
    (hr : r ∈ Ioc 0 d) (hp : 0 < p) (hi : SourceInt m F d) :
    Integrable (reduced m F d r p) phaseMeasure := by
  have hm : ∀ᵐ s ∂phaseMeasure, ‖s‖ ≤ Real.pi :=
    (Sector.regular_ae d).mono fun s hs => by
      rw [Real.norm_eq_abs,abs_of_pos hs.1.1]
      exact hs.1.2
  have hh := (extra_int m h hp).bdd_mul' (f:=fun s : ℝ => s)
    measurable_id.aestronglyMeasurable hm
  exact ((raw_int h hd hr hi).add hh).congr
    (Eventually.of_forall fun s => (reduced_eq m F d r p s).symm)

end
end VortexM2.Clip
