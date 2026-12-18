import VortexM2.SepalFence

open Filter Set
namespace VortexM2.Sepal
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

theorem at_zero : realZ 0 = 1 := by
  have he : centerArg Real.pi = 1 := by
    rw [centerArg,centerA]
    field_simp [Real.pi_ne_zero]
    ring
  simp [realZ,Grove.angle,centerZ,Real.pi_ne_zero,he]

theorem total (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |value i t-realZ t| ≤ (i+1:ℝ)/2^116+t/2^94 := by
  induction i generalizing t with
  | zero =>
    have hh := join hi
    rw [prior,if_pos rfl,unit,Int.cast_pow,Int.cast_ofNat,div_self (by positivity)] at hh
    have he := increase hi ht
    rw [knot,at_zero] at he
    rw [knot] at hh
    norm_num only [Nat.cast_zero]
    linarith only [hh,he]
  | succ i ih =>
    have hv : knot (i+1) ∈ Icc (knot i) (knot (i+1)) :=
      ⟨Sap.knot_mono.monotone (by omega),le_rfl⟩
    have h1 := ih (by omega) hv
    have h2 := join hi
    rw [prior,if_neg (Nat.succ_ne_zero i),Nat.add_sub_cancel,← Stem.right (word i) i] at h2
    change |value (i+1) (knot (i+1))-value i (knot (i+1))| ≤ _ at h2
    have hh := (abs_sub_le _ _ _).trans (add_le_add h2 h1)
    rw [Nat.cast_succ]
    linarith only [hh,increase hi ht]

theorem move (hh : Mask.Near s h) : |centerZ s-centerZ h| ≤ 1/2^144 := by
  have hp := hh.pos
  have hs := hh.domain.1
  have he (x : ℝ) (hx : x ∈ Icc h s) : x ∈ Ioc 0 Real.pi :=
    ⟨hp.trans_le hx.1,hx.2.trans hh.domain.2⟩
  let F := fun x => (1-x/Real.pi)/centerA x * centerZ x^2
  have hd (x : ℝ) (hx : x ∈ Icc h s) :
      HasDerivWithinAt centerZ (F x) (Icc h s) x :=
    (centerZ_deriv (he x hx).1 (he x hx).2).hasDerivWithinAt
  have hc (x : ℝ) (hx : x ∈ Icc h s) : ‖F x‖ ≤ 4/s := by
    have hx' := he x hx
    have hz := Bridge.zmem hx'
    have ha := (Atlas.base_bounds hx').1
    have hn : 0 ≤ 1-x/Real.pi := sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr hx'.2)
    have hv : 1-x/Real.pi ≤ 1 := sub_le_self _ (div_nonneg hx'.1.le Real.pi_pos.le)
    have ht : x/2 ≤ centerA x := by
      have h2 : 1/2 ≤ 1-x/(2*Real.pi) := by
        rw [le_sub_comm,div_le_iff₀ (by positivity)]
        linarith only [hx'.2]
      exact (le_of_eq (by ring : x/2 = x*(1/2))).trans (mul_le_mul_of_nonneg_left h2 hx'.1.le)
    unfold F
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (div_nonneg hn ha.le) (sq_nonneg _))]
    refine (mul_le_of_le_one_right (div_nonneg hn ha.le) (pow_le_one₀ hz.1 hz.2)).trans ?_
    rw [div_le_div_iff₀ ha hs]
    linarith only [mul_le_mul_of_nonneg_right hv hs.le,ht,hh.gap,hx.1,hp]
  have ht := (convex_Icc h s).norm_image_sub_le_of_norm_hasDerivWithin_le hd hc
    (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hh.le)] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left hh.gap (by positivity)).trans_eq
    (by field_simp;ring))

theorem coordinate (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |value i t-centerZ (Mask.angle t)| ≤ 1/2^86 := by
  have hv := time_domain hi ht
  have hn : (i:ℝ) ≤ 10 := by exact_mod_cast hi.le
  exact (abs_sub_le _ _ _).trans ((add_le_add (total hi ht)
    (move (Mask.near hv))).trans (by linarith only [hv.2,hn]))

end
end VortexM2.Sepal
