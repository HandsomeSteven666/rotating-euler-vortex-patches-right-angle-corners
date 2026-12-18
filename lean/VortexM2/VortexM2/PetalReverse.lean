import VortexM2.PetalEnd

open Filter Set
namespace VortexM2.Petal
noncomputable section
open Sector
open Stem (coeff frequency unit)
open Wall (Poly)
open Bud (angle approx scalar scalar_ok)
open Frond (Pair Represents time)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

theorem link (hm : m ∈ Icc 2 3) (hi : i+1 < 10) :
    adjusted m (i+1) (knot (i+1)) = adjusted m i (knot (i+1)) := by
  rw [adjusted,adjusted,factor,factor,model,model,joint hm hi,Bud.joint hm hi]

theorem travel (hm : m ∈ Icc 2 3) (hi : i < 10)
    (ht : t ∈ Icc (knot i) (knot (i+1))) :
    ‖adjusted m i t‖ ≤ ‖adjusted m i (knot (i+1))‖ + angle m t/2^83 := by
  have hd (s : ℝ) (_ : s ∈ Icc t (knot (i+1))) :=
    (adjust_deriv m i s).hasDerivWithinAt (s:=Icc t (knot (i+1)))
  have hx := (Bud.extent hm hi ht).1
  have hb (s : ℝ) (hs : s ∈ Icc t (knot (i+1))) :
      ‖factor m i s*(angle m s:ℂ)*error m i s‖ ≤ angle m t/2^90 := by
    have hw : s ∈ Icc (knot i) (knot (i+1)) := ⟨ht.1.trans hs.1,hs.2⟩
    have hv := (Bud.extent hm hi hw).1
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv]
    have he := mul_le_mul (factor_size hm hi hw) (monotone_angle m hs.1) hv.le (by norm_num)
    exact (mul_le_mul he (residual hm hi hw) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have he := (convex_Icc t (knot (i+1))).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),norm_sub_rev] at he
  have hu := (Sepal.time_domain hi (right_mem_Icc.mpr (ht.1.trans ht.2))).2
  have hg : knot (i+1)-t ≤ 128 := by linarith only [hu,(Sepal.time_domain hi ht).1]
  refine (norm_le_norm_add_norm_sub' _ (adjusted m i (knot (i+1)))).trans ?_
  have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ angle m t/2^90 by positivity)
  linarith only [he,hh]

theorem across (hm : m ∈ Icc 2 3) (hn : i+n = 9)
    (ht : t ∈ Icc (knot i) (knot (i+1))) :
    ‖adjusted m i t‖ ≤ angle m t*(n+2:ℝ)/2^83 := by
  induction n generalizing i t with
  | zero =>
    have hi : i = 9 := by omega
    subst i
    have he := travel hm (by decide) ht
    rw [show knot (9+1) = 128 by norm_num [knot]] at he
    have hl := ht.2
    rw [show knot (9+1) = 128 by norm_num [knot]] at hl
    push_cast
    linarith only [he,last hm,monotone_angle m hl,(Bud.extent hm (by decide) ht).1]
  | succ n ih =>
    have hv : i+1 < 10 := by omega
    have he := ih (i:=i+1) (by omega)
      (left_mem_Icc.mpr (Sap.knot_mono.monotone (Nat.le_succ (i+1))))
    rw [link hm hv] at he
    have hl := mul_le_mul_of_nonneg_right (monotone_angle m ht.2)
      (by positivity : 0 ≤ (n:ℝ)+2)
    push_cast
    linarith only [he,hl,travel hm (by omega) ht]

theorem complete (hm : m ∈ Icc 2 3) (hi : i < 10)
    (ht : t ∈ Icc (knot i) (knot (i+1))) :
    ‖Sepal.expo (angle m t) (approx m i t)-model m i t‖ ≤ angle m t/2^79 := by
  have he := across hm (n:=9-i) (by omega) ht
  have hx := (Bud.extent hm hi ht).1
  have hn : ((9-i:ℕ):ℝ)+2 ≤ 16 := by
    exact_mod_cast (show 9-i+2 ≤ 16 by omega)
  have hh := mul_le_mul_of_nonneg_left hn hx.le
  have hv := Sepal.expo_size hx.le (Bud.range hm hi ht).1
  rw [norm_sub_rev,show model m i t-Sepal.expo (angle m t) (approx m i t) =
      Sepal.expo (angle m t) (approx m i t)*adjusted m i t by
    rw [adjust_eq,← mul_assoc,Sepal.expo,factor,← Complex.exp_add,add_neg_cancel,
      Complex.exp_zero,one_mul],norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans (by linarith only [he,hh])

end
end VortexM2.Petal
