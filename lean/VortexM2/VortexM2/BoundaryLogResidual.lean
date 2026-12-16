import VortexM2.BoundaryLogBottom
import VortexM2.PrimitiveTrace

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

variable {P : ℝ → ℝ}

def density (m : ℕ) (F : ℝ → ℝ) (d s : ℝ) :=
  -((m:ℝ)/d^2) * trace m d (F d) s (rad m (F s))

def residual (m : ℕ) (F : ℝ → ℝ) (d : ℝ) :=
  ∫ s, density m F d s ∂phaseMeasure

theorem residual_eq (hm : 2 ≤ m) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi) :
    Integrable (density m F d) phaseMeasure ∧
    residual m F d = Primitive.total m F d := by
  have hv : 1 ≤ m := by omega
  let g := fun s => Primitive.physical m d (F d) s (F s) / d^2
  let f := fun s => ((m:ℝ)/d^2)*trace m d (F d) s 1
  have hz : Vanishes f := (bottom hv (hf.cap d hd).1 d).scale _
  have hi : Integrable g phaseMeasure := by
    have ht := (inner_int hv (Ioc_subset_Icc_self hd) (hf.cap d hd).1 hf.meas hf.cap).div_const (d^2)
    refine ht.congr ((regular_ae d).mono ?_)
    intro s hs
    exact congrArg (· /d^2) (Primitive.physical_eq hv hd hs _ _)
  have he : density m F d =ᵐ[phaseMeasure] fun s => g s - f s := by
    refine (regular_ae d).mono ?_
    intro s hs
    dsimp only [g,f,density]
    rw [physical hm (Orbit.cosine_lt hs.1)]
    ring
  refine ⟨(hi.sub hz.1).congr he.symm,?_⟩
  rw [residual,integral_congr_ae he,integral_sub hi hz.1,hz.2,sub_zero,Primitive.total,
    ← integral_div]

def Bands (m : ℕ) (F : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ i : Fin 7, ∀ u ∈ Icc (1:ℝ) 2,
    let L := (2:ℝ)^i.val*u
    |residual m F (Limit.angle L)| ≤ ε*(4*Real.pi*L)

theorem bands_iff (hm : 2 ≤ m) (hf : Bridge.Frame P F y) (ε : ℝ) :
    Bands m F ε ↔ Primitive.Bands m F ε := by
  unfold Bands Primitive.Bands
  refine forall_congr' fun i => forall_congr' fun u => forall_congr' fun hu => ?_
  dsimp only
  rw [(residual_eq hm hf (Limit.angle_phase (Limit.angle_ge i.val hu))).2]

end
end VortexM2.BoundaryLog
