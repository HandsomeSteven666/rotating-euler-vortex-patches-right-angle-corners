import VortexM2.DensityProduct

open Set MeasureTheory Filter
namespace VortexM2.Density
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val mul add sum_val mul_val)
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ} {A H : Poly}

theorem series_val (A : Poly) (k : ℕ) (X Y : Poly) (z : ℝ)
    (hx : val X (coord z) = 44^k*chebEval k (2*z-1))
    (hy : val Y (coord z) = 44^(k+1)*chebEval (k+1) (2*z-1)) :
    val (series A X Y) (coord z) =
      (scale:ℝ)*44^(k+A.length) * QPoly.eval (QPoly.weightedCheb k (decode A)) z := by
  induction A generalizing k X Y with
  | nil => simp [series,val,decode,QPoly.weightedCheb,QPoly.eval]
  | cons a A ih =>
    have hn : val (step X Y) (coord z) = 44^(k+2)*chebEval (k+2) (2*z-1) := by
      rw [step_val,hx,hy,chebEval,coord,pow_add,pow_succ]
      ring
    have he := ih (k+1) Y (step X Y) hy hn
    rw [series,sum_val,mul_val,hx,he,List.length_cons,
      show k+1+A.length = k+(A.length+1) by omega,
      show decode (a::A) = (a:ℚ)/(scale:ℚ) :: decode A from rfl,
      QPoly.weightedCheb,QPoly.eval_add,QPoly.eval_scale,QPoly.eval_cheb,
      Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,pow_add]
    have hp : (scale:ℝ) ≠ 0 := by norm_num [scale]
    field_simp
    ring

theorem coeff_val (A : Poly) (z : ℝ) :
    val (coeff A) (coord z) = (base A:ℝ)*centerPolynomial (decode A) z := by
  have he := series_val A 0 [1] [-43,1] z
    (by simp [val,chebEval]) (by norm_num [val,coord,chebEval];ring)
  simp only [Nat.zero_add,QPoly.eval_weightedCheb] at he
  rw [coeff,he,base,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,centerPolynomial]

end
end VortexM2.Density
