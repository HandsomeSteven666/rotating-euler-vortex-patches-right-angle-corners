import VortexM2.ScalarQuadrature
import VortexM2.Center34Closure

open Set MeasureTheory Filter
namespace VortexM2.Scalar
open FiniteCert HatMesh
noncomputable section
variable {g : HatMesh} {k : ℕ} {s u x y : ℝ} {d : Data} {w : Array ℤ}

variable {m : ℕ} {F : ℝ → ℝ} {Y κ : ℝ}

def total (m : ℕ) (F : ℝ → ℝ) (x : ℝ) :=
  ∫ s, Sector.weight m (F s) * kernelW x (F x) s (F s) ∂phaseMeasure

/-- Normalization cancels before integration. At the pinned endpoint
the total real inverse returns the required zero row. -/
def physical (m : ℕ) (F : ℝ → ℝ) (x : PhaseInterval) (s : ℝ) :=
  -((x:ℝ)*total m F x)⁻¹ * (s * Low.density m F x s)

theorem physical_zero (m : ℕ) (F : ℝ → ℝ) (s : ℝ) : physical m F zeroPhase s = 0 := by
  change -((0:ℝ)*_)⁻¹ * _ = 0
  simp

theorem physical_int (hm : 1 ≤ m) (hf : Measurable F) (hb : Sector.Cap F Y κ) :
    Valid (physical m F) := by
  intro x
  rcases x.2.1.eq_or_lt with he|hp
  · have hx : x = zeroPhase := Subtype.ext he.symm
    rw [hx,funext (physical_zero m F)]
    exact integrable_zero _ _ _
  have hi := Sector.source_int hm x.2 (hb x ⟨hp,x.2.2⟩).1 hf hb
    (show Measurable (fun s : ℝ => s) from measurable_id) zero_le_one
    (fun s hs => by rw [abs_of_pos hs.1,one_mul])
  exact hi.const_mul _

theorem pair_physical (m : ℕ) (F : ℝ → ℝ) (x : PhaseInterval) (f : WeightedBanach) :
    pair (physical m F x) f =
      -((x:ℝ)*total m F x)⁻¹ * ∫ s, sourceDirection f s * Low.density m F x s ∂phaseMeasure := by
  unfold physical
  rw [pair_const,pair]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  change s * Low.density m F x s * f.1 (clampPhase s) =
    s * f.1 (clampPhase s) * Low.density m F x s
  ring

theorem cancel (x : PhaseInterval) (B S : ℝ) (hp : 0 < (x:ℝ)) :
    -((1/(4*Real.pi)*B)/((x:ℝ)*endpointWeight x))⁻¹ *
      ((1/(4*Real.pi)*S)/((x:ℝ)^2*endpointWeight x)) = -((x:ℝ)*B)⁻¹*S := by
  have hl : 0 < endpointWeight x := zero_lt_one.trans_le (endpointWeight_ge_one x hp)
  by_cases hb : B = 0
  · simp [hb]
  field_simp
  ring

theorem physical_row (m : ℕ) (F : ℝ → ℝ) (x : PhaseInterval) (f : WeightedBanach) :
    (-Low.diag m F x)⁻¹ * Low.row m F (sourceDirection f) x = pair (physical m F x) f := by
  rw [pair_physical,Low.diag,Low.row,Low.den,Sector.source]
  rcases x.2.1.eq_or_lt with he|hp
  · simp [← he]
  rw [if_neg hp.ne',inv_neg,Sector.boundary]
  exact cancel x (total m F x) _ hp

#print axioms physical_row

end
end VortexM2.Scalar
