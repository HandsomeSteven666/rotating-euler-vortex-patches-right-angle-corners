import VortexM2.CotinusLaws

open Filter Set
namespace VortexM2.Cotinus
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Ulmus (inner powerSum amplitude D₃ amplitude_eq)
open Acer (quotient denom)
open Lens (root)
open Prunus (target factor expr before)
variable {B₀ B₁ : ℕ → ℂ} {δ : ℝ}


theorem inner_bounds (hp : Profile m F M) (hs : s ∈ Ioc 0 Real.pi) :
    1/81 ≤ ‖inner m F s‖ ∧ ‖inner m F s‖ ≤ 1 ∧ 0 ≤ (inner m F s).re := by
  have hm : 2 ≤ (m:ℝ) := by exact_mod_cast hp.order.1
  have hn : 0 < (m:ℝ) := two_pos.trans_le hm
  have hs' := hs.1
  have hw : F s ≤ 8 := by
    refine (le_abs_self _).trans ?_
    rw [hp.graph.frame.graph _ hs,abs_mul]
    exact (mul_le_mul (Crest.amp_le hs) (hp.graph.frame.q (Bridge.zmem hs))
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [Ulmus.inner,Ash.rebuild hp.order.1 hs.1,mfoldPolarPoint,Complex.norm_conj,norm_mul,
    polarUnit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,Complex.conj_re,Complex.re_ofReal_mul]
  refine ⟨?_,BoundaryLog.radius m (hp.graph.frame.cap _ hs).1,?_⟩
  · have he : Real.exp (F s/m) ≤ 81 := by
      refine (Real.exp_le_exp.mpr ((div_le_iff₀ hn).mpr (by linarith only [hw,hm]) :
        F s/(m:ℝ) ≤ 4)).trans ?_
      rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le Atlas.exp_one 4).trans (by norm_num)
    rw [abs_of_pos (Real.exp_pos _),Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) he
  apply mul_nonneg (Real.exp_pos _).le
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith only [Real.pi_pos,div_pos hs' hn],
    (div_le_iff₀ hn).mpr (by linarith only [mul_le_mul_of_nonneg_left hm Real.pi_pos.le,hs.2])⟩

theorem cubic_lower (hu : 0 ≤ U.re) : 3/4 ≤ ‖D₃ U‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he : ‖D₃ U‖^2 = (U.re^2+U.im^2-1/2)^2 + 3/4 +
      2*U.re*(U.re^2+U.im^2+1)+4*U.re^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,D₃,sq]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.one_re,Complex.one_im]
    ring
  rw [he]
  linarith only [sq_nonneg (U.re^2+U.im^2-1/2), sq_nonneg U.re,
    show 0 ≤ 2*U.re*(U.re^2+U.im^2+1) by positivity]

end
end VortexM2.Cotinus
