import VortexM2.WingMain
import VortexM2.BoundaryLogTurnLog

open Set MeasureTheory Filter
namespace VortexM2.Tangent
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Primitive (rad)

open Complex (exp log)

theorem two_term (hx : ‖X‖ ≤ e) (hy : ‖Y‖ ≤ e) (he : e ≤ 1) :
    ‖exp X - exp Y - (X-Y)‖ ≤ 2*e^2 := by
  have ha := (Complex.norm_exp_sub_one_sub_id_le (hx.trans he)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hb := (Complex.norm_exp_sub_one_sub_id_le (hy.trans he)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hy 2)
  rw [show exp X - exp Y - (X-Y) = (exp X-1-X)-(exp Y-1-Y) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))

theorem one_term (hx : ‖X‖ ≤ e) (he : e ≤ 1) : ‖exp X-1‖ ≤ 2*e := by
  have ha := (Complex.norm_exp_sub_one_sub_id_le (hx.trans he)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have ht := norm_sub_le_norm_sub_add_norm_sub (exp X-1) X 0
  rw [sub_zero,sub_zero] at ht
  linarith only [ha,hx,ht,mul_le_mul_of_nonneg_left he ((norm_nonneg _).trans hx)]

theorem squares (hx : ‖X‖ ≤ 512*d) (hy : ‖Y‖ ≤ 512*d) (hd : d ≤ 1/2^108) :
    ‖exp X ^ 2 - exp Y ^ 2 - 2*(X-Y)‖ ≤ 2^21*d^2 := by
  have ha : ‖X+X‖ ≤ 1024*d := (norm_add_le _ _).trans (by linarith only [hx])
  have hb : ‖Y+Y‖ ≤ 1024*d := (norm_add_le _ _).trans (by linarith only [hy])
  have hu := two_term ha hb (by linarith only [hd])
  rw [Complex.exp_add,Complex.exp_add,← sq,← sq,show X+X-(Y+Y) = 2*(X-Y) by ring] at hu
  exact hu.trans_eq (by ring)

theorem linear (hx : ‖X‖ ≤ 512*d) (hy : ‖Y‖ ≤ 512*d) (hb : ‖B‖ ≤ 512*d)
    (hd : d ≤ 1/2^108) (hx' : ‖exp X‖ ≤ 1) (hb' : ‖exp B‖ ≤ 1) :
    ‖(exp B-exp Y)*(exp X+exp B)-2*(B-Y)‖ ≤ 2^22*d^2 := by
  have he : 512*d ≤ 1 := by linarith only [hd]
  have ha : ‖exp X+exp B‖ ≤ 2 := (norm_add_le _ _).trans (by linarith only [hx',hb'])
  have hu : ‖exp X+exp B-2‖ ≤ 2048*d := by
    rw [show exp X+exp B-2 = (exp X-1)+(exp B-1) by ring]
    exact (norm_add_le _ _).trans (by linarith only [one_term hx he,one_term hb he])
  have hv : ‖B-Y‖ ≤ 1024*d := (norm_sub_le _ _).trans (by linarith only [hb,hy])
  have hp : 0 ≤ d := by linarith only [norm_nonneg X,hx]
  rw [show (exp B-exp Y)*(exp X+exp B)-2*(B-Y) =
    (exp B-exp Y-(B-Y))*(exp X+exp B)+(B-Y)*(exp X+exp B-2) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul (two_term hb hy he) ha (norm_nonneg _) (by positivity))
    (mul_le_mul hv hu (norm_nonneg _) (by positivity))).trans (by linarith only [sq_nonneg d])

end
end VortexM2.Tangent
