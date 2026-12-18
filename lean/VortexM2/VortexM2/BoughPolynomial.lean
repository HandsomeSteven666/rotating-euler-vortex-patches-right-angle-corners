import VortexM2.DiskProfile

open Set MeasureTheory Filter
namespace VortexM2.Bough
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Wall (Poly val mul add sum_val mul_val)
open Density (mass scale decode radix half pack pack_add pack_mul mass_add mass_mul mass_pos)

/-- Recenter the profile at z = 1/16 so that Re (1/z) ≥ 8 suffices. -/
def step (X Y : Poly) := add (add (mul (-14) Y) (0 :: mul 2 Y)) (mul (-64) X)

def series : Poly → Poly → Poly → Poly
  | [], _, _ => []
  | a::c, X, Y => add (mul (a*8^(c.length+1)) X) (series c Y (step X Y))

def coeff (A : Poly) := series A [1] [-7,1]
def base (A : Poly) := scale * 8^A.length

def coord (z : ℝ) := 16*z-1

theorem step_val (X Y : Poly) (x : ℝ) :
    val (step X Y) x = 2*(x-7)*val Y x - 8^2*val X x := by
  rw [step,sum_val,sum_val,mul_val,mul_val,val,mul_val]
  push_cast
  ring

theorem series_val (A : Poly) (k : ℕ) (X Y : Poly) (z : ℝ)
    (hx : val X (coord z) = 8^k*chebEval k (2*z-1))
    (hy : val Y (coord z) = 8^(k+1)*chebEval (k+1) (2*z-1)) :
    val (series A X Y) (coord z) =
      (scale:ℝ)*8^(k+A.length) * QPoly.eval (QPoly.weightedCheb k (decode A)) z := by
  induction A generalizing k X Y with
  | nil => simp [series,val,decode,QPoly.weightedCheb,QPoly.eval]
  | cons a A ih =>
    have hn : val (step X Y) (coord z) = 8^(k+2)*chebEval (k+2) (2*z-1) := by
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
  have he := series_val A 0 [1] [-7,1] z
    (by simp [val,chebEval]) (by norm_num [val,coord,chebEval];ring)
  simp only [Nat.zero_add,QPoly.eval_weightedCheb] at he
  rw [coeff,he,base,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,centerPolynomial]

def compute : Poly → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | a::c, x, y => a*8^(c.length+1)*x + compute c y ((2*radix-14)*y - 64*x)

def price : Poly → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | a::c, x, y => (a.natAbs:ℤ)*8^(c.length+1)*x + price c y (16*y+64*x)

theorem pack_step (X Y : Poly) :
    pack (step X Y) = (2*radix-14)*pack Y - 64*pack X := by
  rw [step,pack_add,pack_add,pack_mul,pack_mul,pack,pack_mul]
  ring

theorem pack_series (A X Y : Poly) :
    pack (series A X Y) = compute A (pack X) (pack Y) := by
  induction A generalizing X Y with
  | nil => rfl
  | cons a A ih => rw [series,pack_add,pack_mul,ih,pack_step,compute]

theorem mass_step (X Y : Poly) :
    mass (step X Y) ≤ 16*mass Y + 64*mass X := by
  unfold step
  refine ((mass_add _ _).trans (add_le_add (mass_add _ _) le_rfl)).trans ?_
  rw [mass_mul,mass,mass_mul,mass_mul]
  norm_num
  exact le_of_eq (by ring)

theorem series_cost (A X Y : Poly) {x y : ℤ} (hx : mass X ≤ x) (hy : mass Y ≤ y) :
    mass (series A X Y) ≤ price A x y := by
  induction A generalizing X Y x y with
  | nil => exact le_rfl
  | cons a A ih =>
    have hb : mass (step X Y) ≤ 16*y+64*x :=
      (mass_step _ _).trans (add_le_add (mul_le_mul_of_nonneg_left hy (by norm_num))
        (mul_le_mul_of_nonneg_left hx (by norm_num)))
    rw [series,price]
    refine (mass_add _ _).trans (add_le_add ?_ (ih _ _ hy hb))
    rw [mass_mul,Int.natCast_natAbs,abs_mul,abs_of_pos
      (by positivity : 0 < (8:ℤ)^(A.length+1))]
    exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem coeff_cost (A : Poly) : mass (coeff A) ≤ price A 1 8 :=
  series_cost _ _ _ (by norm_num [mass]) (by norm_num [mass])

theorem base_pos (A : Poly) : (0:ℝ) < base A := by
  unfold base
  exact_mod_cast (show (0:ℤ) < scale*8^A.length by unfold scale; positivity)

end
end VortexM2.Bough
