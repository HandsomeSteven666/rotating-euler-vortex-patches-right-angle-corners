import VortexM2.TangentShift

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

def raw (X Y B : ℂ) := (exp X^2-exp Y^2)*step X Y B - (exp B-exp Y)*(exp X+exp B)
def flat (X Y B : ℂ) := 2*(X-Y)*slope X Y B - 2*(B-Y)

theorem compare (hp : 0 < d) (hd : d ≤ 1/2^108) (hx : ‖X‖ ≤ 512*d)
    (hy : ‖Y‖ ≤ 512*d) (hb : ‖B‖ ≤ 512*d) (hx' : ‖exp X‖ ≤ 1) (hb' : ‖exp B‖ ≤ 1)
    (hc : d/2^82 ≤ |(X-Y).im|) (he : ‖log (exp X-exp B)-log (X-B)‖ ≤ 28800*d)
    (hs : ‖step X Y B‖ ≤ 640) :
    ‖raw X Y B-flat X Y B‖ ≤ 2^31*d^2 := by
  have ha := pair_move hp hd hx hy hc he
  rw [raw,flat,sub_sub_sub_comm]
  have ht : ‖(exp X^2-exp Y^2)*step X Y B-2*(X-Y)*slope X Y B‖ ≤
      2^21*d^2*640+2*(2^25*d^2) := by
    rw [show (exp X^2-exp Y^2)*step X Y B-2*(X-Y)*slope X Y B =
        (exp X^2-exp Y^2-2*(X-Y))*step X Y B + 2*(X-Y)*(step X Y B-slope X Y B) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,mul_assoc]
    exact add_le_add (mul_le_mul (squares hx hy hd) hs (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2))
  exact (norm_sub_le _ _).trans ((add_le_add ht (linear hx hy hb hd hx' hb')).trans
    (by linarith only [sq_nonneg d]))

theorem logBound (hf : 1/2^300 ≤ d/2^100) (hc : Clear (d/2^100) (X-Y))
    (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) : ‖log (X-Y)‖ ≤ 320 := by
  exact (log_safe (fun x h => (le_trans (by linarith only [hf]) (hc x h)))
    ((norm_sub_le _ _).trans (by linarith only [hx,hy]))).2

theorem turn_piece (hr : exp X = (r:ℂ)) (hc : exp B = c) (hu : exp Y = u*c) :
    piece u c r = raw X Y B := by
  rw [piece,raw,step,delta,hr,hc,hu]
  ring

end
end VortexM2.Tangent
