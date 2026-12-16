import VortexM2.TangentFirst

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

theorem clear (hz : a ≤ |z.im|) : Clear a z := by
  intro x _
  have he := Complex.abs_im_le_norm (z+(x:ℂ))
  rw [Complex.add_im,Complex.ofReal_im,add_zero] at he
  exact hz.trans he

theorem small_move (hs : 0 < s) (hu : s ≤ 1/512) (hx : ‖X‖ ≤ 5*s) (hb : ‖B‖ ≤ 5*s)
    (hc : s/3 ≤ |(X-B).im|) :
    ‖log (exp X-exp B) - log (X-B)‖ ≤ 300*s := by
  have hv := two_term hx hb (by linarith only [hu])
  have he : ‖exp X-exp B-(X-B)‖ ≤ s/3/2 :=
    hv.trans (by linarith only [hs,mul_le_mul_of_nonneg_left hu hs.le])
  have hd := (clear hc).shift (by positivity) he
  rw [add_sub_cancel] at hd
  exact hd.trans ((div_le_iff₀ (by positivity : 0 < s/3)).mpr (by linarith only [hv]))

theorem cross_move (hp : 0 < d) (hd : d ≤ 1/2^108)
    (hx : ‖X‖ ≤ 512*d) (hy : ‖Y‖ ≤ 512*d) (hc : d/2^82 ≤ |(X-Y).im|) :
    ‖X-Y‖ * ‖log (exp X-exp Y)-log (X-Y)‖ ≤ 2^20*d^2 := by
  have hv := two_term hx hy (by linarith only [hd])
  have he : ‖exp X-exp Y-(X-Y)‖ ≤ d/2^82/2 :=
    hv.trans (by linarith only [hp,mul_le_mul_of_nonneg_left hd hp.le])
  exact ((clear hc).weighted (by positivity) he).trans (by linarith only [hv])

def step (X Y B : ℂ) := log (exp X-exp Y)-log (exp X-exp B)
def slope (X Y B : ℂ) := log (X-Y)-log (X-B)

theorem pair_move (hp : 0 < d) (hd : d ≤ 1/2^108)
    (hx : ‖X‖ ≤ 512*d) (hy : ‖Y‖ ≤ 512*d) (hc : d/2^82 ≤ |(X-Y).im|)
    (he : ‖log (exp X-exp B)-log (X-B)‖ ≤ 28800*d) :
    ‖X-Y‖ * ‖step X Y B-slope X Y B‖ ≤ 2^25*d^2 := by
  have hv : ‖X-Y‖ ≤ 1024*d := (norm_sub_le _ _).trans (by linarith only [hx,hy])
  rw [step,slope,sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
  rw [mul_add]
  exact (add_le_add (cross_move hp hd hx hy hc)
    (mul_le_mul hv he (norm_nonneg _) (by positivity))).trans (by linarith only [sq_nonneg d])

end
end VortexM2.Tangent
