import VortexM2.AtlasSound

open Set MeasureTheory Filter
namespace VortexM2.Atlas
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val add mul mul_val sum_val)
open Density (mass pack mass_add mass_mul mass_pos pack_add pack_mul decode)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ} {i j k : ℕ}
open Density (scale)

theorem series_val (i : ℕ) (A : Poly) (k : ℕ) (X Y : Poly) (z : ℝ)
    (hx : val X (point i z) = 48^k*chebEval k (2*z-1))
    (hy : val Y (point i z) = 48^(k+1)*chebEval (k+1) (2*z-1)) :
    val (series i A X Y) (point i z) =
      (scale:ℝ)*48^(k+A.length) * QPoly.eval (QPoly.weightedCheb k (decode A)) z := by
  induction A generalizing k X Y with
  | nil => simp [series,val,decode,QPoly.weightedCheb,QPoly.eval]
  | cons a A ih =>
    have hn : val (next i X Y) (point i z) = 48^(k+2)*chebEval (k+2) (2*z-1) := by
      rw [next_val,hx,hy,chebEval,pow_add,pow_succ]
      ring
    have he := ih (k+1) Y (next i X Y) hy hn
    rw [series,sum_val,mul_val,hx,he,List.length_cons,
      show k+1+A.length = k+(A.length+1) by omega,
      show decode (a::A) = (a:ℚ)/(scale:ℚ) :: decode A from rfl,
      QPoly.weightedCheb,QPoly.eval_add,QPoly.eval_scale,QPoly.eval_cheb,
      Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,pow_add]
    have hp : (scale:ℝ) ≠ 0 := by norm_num [scale]
    field_simp
    ring

theorem coeff_val (i : ℕ) (A : Poly) (z : ℝ) :
    val (coeff A i) (point i z) = (base A:ℝ)*centerPolynomial (decode A) z := by
  have he := series_val i A 0 [1] [offset i,radius i] z
    (by simp [val,chebEval]) (by
      simp only [val,mul_zero,add_zero,Nat.zero_add,pow_one,chebEval]
      rw [mul_comm (point i z),point_step])
  simp only [Nat.zero_add,QPoly.eval_weightedCheb] at he
  rw [coeff,he,base,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,centerPolynomial]

theorem vector_val (i : ℕ) (A : Poly) (z : ℝ) :
    val (vector A i) (point i z) = 96*(base A:ℝ)*mellinQ (Hol.source A) z := by
  rw [vector,sum_val,sum_val,mul_val,val,val,val,mul_val,coeff_val,Hol.source,mellinQ]
  push_cast
  linear_combination -(base A:ℝ)*centerPolynomial (decode A) z * point_eq i z

end
end VortexM2.Atlas
