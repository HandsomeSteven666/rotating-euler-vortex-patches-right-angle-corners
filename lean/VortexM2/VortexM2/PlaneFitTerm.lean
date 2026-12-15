import VortexM2.PlaneFitFit
import VortexM2.FineWeight

open Set MeasureTheory Filter
namespace VortexM2.PlaneFit
noncomputable section
open LogFit
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Window (gap gi)
open Bridge (R rp big Frame shift P2 P3)
open Primitive (logAnti moved plane)
variable {q h w f g l : ℝ} {c : Block} {i : Fin 32} {j k : ℕ}
variable {P G : ℝ → ℝ} {Y : ℝ}
variable {Q : ℕ → ℝ}

def contribution (Q : ℕ → ℝ) (j : ℕ) (c : Block) (k : ℕ) (i : Fin 32) :=
  Fine.weight i * (step c k * plane (Q (Fine.zi j)) (site c k i) (Q (input j c k i)))

theorem weight_error (hk : k < count c) (i : Fin 32) (he : |a-b| ≤ 1/2^151)
    (hb : |b| ≤ 2^74) :
    |gauss32Weight i * (step c k * a) - Fine.weight i * (step c k * b)| ≤ 1/2^91 := by
  have hz : gauss32Weight i * (step c k * a) - Fine.weight i * (step c k * b) =
      step c k * (gauss32Weight i * (a-b) + (gauss32Weight i - Fine.weight i) * b) := by ring
  rw [hz,abs_mul]
  refine (mul_le_mul (step_abs hk) (abs_add_le _ _) (abs_nonneg _) (by positivity)).trans ?_
  rw [abs_mul,abs_mul]
  have ha := mul_le_mul (mass i) he (abs_nonneg _) (by norm_num)
  have ht := mul_le_mul (Fine.weight_error i) hb (abs_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left (add_le_add ha ht) (by positivity)).trans (by norm_num)

theorem term_error (hg : Frame P G Y) (hl : Flat.Lip P) (hq : Accurate P Q)
    (hj : j < 176) (hk : k < count c) (i : Fin 32) :
    |term (Primitive.sectionAt P (zeta j)) c k i - contribution Q j c k i| ≤ 1/2^91 := by
  have h := fits hg hl hq hj hk i
  exact weight_error hk i (plane_close h) (plane_bound h.dst)

end
end VortexM2.PlaneFit
