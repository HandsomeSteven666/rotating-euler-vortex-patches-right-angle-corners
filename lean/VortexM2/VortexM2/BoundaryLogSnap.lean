import VortexM2.BoundaryLogWeighted

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

def snap (x : ℝ) := (⌊x*2^384+1/2⌋:ℝ)/2^384
def snapC (z : ℂ) : ℂ := ⟨snap z.re, snap z.im⟩

set_option exponentiation.threshold 512 in
theorem snap_close (x : ℝ) : |snap x-x| ≤ unitError/2 := by
  have hl := Int.floor_le (x*2^384+1/2)
  have hu := Int.lt_floor_add_one (x*2^384+1/2)
  unfold snap unitError
  rw [abs_le]
  constructor <;> linarith only [hl,hu]

theorem snapC_close (z : ℂ) : ‖snapC z-z‖ ≤ unitError := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |snap z.re-z.re|+|snap z.im-z.im| ≤ unitError
  linarith only [snap_close z.re,snap_close z.im]

def snapped (z : ℂ) := snapC (Complex.log (snapC z))

theorem snapped_ok : LogApprox snapped :=
  approx_of_round fun z _ _ => ⟨snapC z,snapC_close z,snapC_close _⟩

set_option exponentiation.threshold 512 in
theorem snapC_slit (hz : Clear (1/2^300) z) : snapC z ∈ Complex.slitPlane :=
  hz.slit ((snapC_close z).trans_lt (by unfold unitError;norm_num))

end
end VortexM2.BoundaryLog
