import VortexM2.MotionSignal

open Set MeasureTheory Filter
namespace VortexM2.Motion
open Sector Low
noncomputable section
variable {m : ℕ} {r s d t y u z a b M : ℝ} {G H : ℝ → ℝ} {c : List ℚ} {x : E}

def lead (m : ℕ) (G : ℝ → ℝ) (v : E) (d : PhaseInterval) :=
  row m G (sourceDirection v) d - diag m G d * v.1 d

theorem identity (hm : 2 ≤ m) (hc : Small c) (hx : x ∈ region)
    {d : PhaseInterval} (hd : 0 < (d:ℝ)) (v : E) :
    Integrable (signal m (graph c x) v d) μ ∧
    (∫ s, signal m (graph c x) v d s ∂μ) =
      (4*Real.pi*den d)*lead m (graph c x) v d := by
  let G := graph c x
  let f := fun s => sourceDirection v s * density m G d s
  let g := fun s => weight m (G s) * kernelW d (G d) s (G s)
  have hi : Integrable f μ := densInt hm (profile hc hx) (tight hc hx) d hd v
  have hg : Measurable G := (profile hc hx).cont.measurable
  have hj : Integrable g μ := by
    refine (env_int ⟨hd,d.2.2⟩).1.mono'
      (((weight_cont m).measurable.comp hg).mul
        (measurable_kernelW_phase d (G d) hg)).aestronglyMeasurable ?_
    filter_upwards [regular_ae d] with s hs
    have h := At.of_graph hc hx ⟨hd,d.2.2⟩ hs
    rw [Real.norm_eq_abs]
    exact hw d.2 hs (by rw [abs_of_nonneg h.ht.1]; exact h.top) h.hy.le h.cap
  have he : signal m G v d = fun s => f s - (d*v.1 d)*g s := by
    funext s
    unfold signal f g block density
    ring
  change Integrable (signal m G v d) μ ∧ (∫ s, signal m G v d s ∂μ) = _
  rw [he]
  refine ⟨hi.sub (hj.const_mul _),?_⟩
  rw [integral_sub hi (hj.const_mul _),integral_const_mul]
  change _ = (4*Real.pi*den d)*lead m G v d
  rw [lead,row,diag,if_neg hd.ne']
  change _ = 4*Real.pi*den d * (1/(4*Real.pi)*(∫ s, f s ∂μ)/den d -
    (1/(4*Real.pi)*(∫ s, g s ∂μ)/(d*endpointWeight d))*v.1 d)
  have hl : 0 < endpointWeight d := zero_lt_one.trans_le (endpointWeight_ge_one d hd)
  unfold den
  field_simp
  ring

theorem dominated {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (he : ∀ᵐ s ∂μ, |f s| ≤ M*g s) :
    |∫ s, f s ∂μ| ≤ M*∫ s, g s ∂μ := by
  rw [← integral_const_mul,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae hf.norm (hg.const_mul _) (by simpa only [Real.norm_eq_abs] using he))

end
end VortexM2.Motion
