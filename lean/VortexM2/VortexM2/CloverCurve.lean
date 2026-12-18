import VortexM2.CloverStrip

open Filter Set
namespace VortexM2.Clover
noncomputable section
open Sector
open BoundaryLog
open Primitive (rad)
open Graded (place table)
open Complex (log)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open scoped Topology
variable {f g : ℝ → ℂ} {f' g' : ℂ}

def Allowed (z : ℂ) := z = 0 ∨ z ∈ Complex.slitPlane
def squareLog (z : ℂ) := z^2*log z
def response (z w : ℂ) := z*(log z-log w)

theorem phi_zero : ContinuousAt phi 0 := BoundaryLog.xt_zero

theorem square_zero (hf : HasDerivAt f f' t) (hz : f t = 0) :
    HasDerivAt (fun s => squareLog (f s)) 0 t := by
  have he : ContinuousAt (fun s => phi (f s)) t :=
    (show ContinuousAt phi (f t) by rw [hz];exact phi_zero).comp hf.continuousAt
  have hv := (hasDerivAt_iff_tendsto_slope.mp hf).mul
    (he.tendsto.mono_left (nhdsWithin_le_nhds (s:={t}ᶜ)))
  rw [hz,show phi 0 = 0 by simp [phi],mul_zero] at hv
  rw [hasDerivAt_iff_tendsto_slope]
  apply hv.congr'
  filter_upwards with y
  simp only [slope_def_module,hz,squareLog,phi,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero,
    smul_mul_assoc,sq,mul_assoc]

theorem square_derivative (hf : HasDerivAt f f' t) (hz : Allowed (f t)) :
    HasDerivAt (fun s => squareLog (f s)) (2*f'*phi (f t)+f t*f') t := by
  rcases hz with he|he
  · convert square_zero hf he using 1
    simp [phi,he]
  have hn := Complex.slitPlane_ne_zero he
  have hh := (hf.mul hf).mul (hf.clog_real he)
  convert hh using 1
  · funext s
    rw [squareLog,sq]
  · rw [phi]
    field_simp
    ring

theorem pair_derivative (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (hz : Allowed (f t)) (hw : g t ∈ Complex.slitPlane) :
    HasDerivAt (fun s => f s*response (f s) (g s))
      (2*f'*response (f t) (g t)+f t*f'-f t^2*(g'/g t)) t := by
  have hh := (square_derivative hf hz).sub ((hf.mul hf).mul (hg.clog_real hw))
  convert hh using 1
  · funext s
    rw [response,squareLog]
    ring
  · rw [response,phi]
    ring

end
end VortexM2.Clover
