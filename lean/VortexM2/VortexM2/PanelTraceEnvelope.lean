import VortexM2.PanelTraceCurvature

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

def reach (i : ℕ) : ℝ := dial i / 9

theorem round_dominates (i y : ℕ) : reach i*y ≤ roundUp i y := by
  have hh : dial i*y ≤ 9*roundUp i y := by unfold roundUp; omega
  rw [reach,div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ)<9),mul_comm _ (9:ℝ)]
  exact_mod_cast hh

theorem round_grows (i y : ℕ) : y ≤ roundUp i y := by
  have he : 9 ≤ dial i := by unfold dial;split <;> decide
  have hh := Nat.mul_le_mul_right y he
  unfold roundUp
  omega

open Disk (value)

structure Envelope (A : Poly) (Z X : ℂ) (p : ℕ × ℕ × ℕ) : Prop where
  size : ‖value A Z‖ ≤ p.1
  distance : ‖value A Z-value A X‖ ≤ p.2.1*‖Z-X‖
  slope : ‖deriv (value A) Z‖ ≤ p.2.1
  variation : ‖deriv (value A) Z-deriv (value A) X‖ ≤ p.2.2*‖Z-X‖

theorem empty_envelope (h : mass A = 0) (Z X : ℂ) (p : ℕ × ℕ × ℕ) : Envelope A Z X p := by
  have he : value A = fun _ => 0 := by
    induction A with
    | nil => rfl
    | cons a A ih =>
      have hh := Density.mass_pos A
      rw [mass] at h
      have hv := ih (by omega)
      funext W
      rw [value,hv,show a = 0 by omega]
      simp
  constructor <;> simp [he] <;> positivity

theorem value_step (a : ℤ) (A : Poly) (Z : ℂ) :
    deriv (value (a::A)) Z = value A Z + Z*deriv (value A) Z := by
  have he := (hasDerivAt_const Z (a:ℂ)).add
    ((hasDerivAt_id Z).mul (Disk.value_holo A Z).differentiableAt.hasDerivAt)
  exact he.deriv.trans (by simp)

end
end VortexM2.PanelTrace
