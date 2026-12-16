import VortexM2.PanelTraceEnvelope
import VortexM2.AtlasCover

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open Density (pack mass half radix last high)
open Atlas (base vector)
open Wall (Poly)

variable {i : ℕ}

theorem reach_lt (i : ℕ) : reach i < 2 := by
  unfold reach dial
  split <;> norm_num

theorem segment_cover (n : ℕ) (hx : 5/6 ≤ x) (hy : x ≤ 6*((n:ℝ)+1)+31/6) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ n+1 ∧ |x-6*(i:ℝ)| ≤ 31/6 := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,le_rfl,?_⟩
    rw [abs_le]
    push_cast at hy ⊢
    constructor <;> linarith
  | succ n ih =>
    by_cases hl : x ≤ 6*((n:ℝ)+1)+31/6
    · obtain ⟨i,hi,hj,hk⟩ := ih hl
      refine ⟨i,hi,by omega,hk⟩
    refine ⟨n+2,by omega,le_rfl,?_⟩
    rw [abs_le]
    push_cast at hy ⊢
    constructor <;> linarith

theorem selected (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i ≤ 16, |96*x-(Atlas.center i:ℝ)|+1/2 ≤ reach i*(Atlas.radius i:ℝ) := by
  by_cases hl : 96*x ≤ 5/6
  · refine ⟨0,by decide,?_⟩
    norm_num [reach,dial,Atlas.radius,Atlas.center]
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hx.1)]
    linarith only [hl]
  by_cases hh : 96-5/6 ≤ 96*x
  · refine ⟨16,le_rfl,?_⟩
    norm_num [reach,dial,Atlas.radius,Atlas.center]
    rw [abs_of_nonpos (by linarith only [hx.2] : 96*x-96 ≤ 0)]
    linarith only [hh]
  obtain ⟨i,h0,h1,he⟩ := segment_cover (x:=96*x) 14 (by linarith) (by norm_num;linarith)
  refine ⟨i,by omega,?_⟩
  rw [Atlas.radius,if_neg (by omega),reach,dial,if_neg (by omega),Atlas.center]
  push_cast
  linarith only [he]

theorem coord_cover (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i ≤ 16, ∀ Z : ℂ, ‖Z-x‖ ≤ 1/192 → ‖Atlas.coord i Z‖ ≤ reach i := by
  obtain ⟨i,hi,he⟩ := selected hx
  refine ⟨i,hi,?_⟩
  intro Z hz
  have hp : (0:ℝ) < Atlas.radius i := by exact_mod_cast Atlas.radius_pos i
  have hh : (96:ℂ)*Z-Atlas.center i =
      96*(Z-x) + Complex.ofReal (96*x-(Atlas.center i:ℝ)) := by push_cast;ring
  rw [Atlas.coord,norm_div,← Complex.ofReal_intCast (Atlas.radius i),Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp,hh]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  linarith only [he,hz]

end
end VortexM2.PanelTrace
